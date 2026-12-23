import LLVM2Lean.IR.Concurrency.HeapKit
import FVM.Libraries.SyncObjects.Logic

/-!
# The mutex's specification on the heap: the lock resource, taking and releasing it

The pool's program logic, with the blocking reason `Wait.cond`, on the LLVM
instance over the heap (`heapL`; docs: threads and GPU launches, "The pool logic on LLVM threads").
The lock is the one of `pthread_mutex_lock` and `_unlock` (`FVM.SyncObjects.Mutex.lock`, `unlock`)
without their environment frame (`mutexLockH`, `mutexUnlockH`, at the accesses `heapOps`,
`IR/Concurrency/Rmw.lean`): its word at `pL` is `0` when free and `ownerWord n = n + 1` while the
thread whose owner code is `n` holds it (the client's numbering of its threads,
`FVM.SyncObjects.SyncOps.owner`: the code of the id, `Tid.enc`, or another); taking it is a
compare-exchange from `0` to the owner word, which on failure blocks the thread until the word
changes; releasing it is an exchange with `0` whose result is checked against the owner word. A
relock, a release by a thread that does not hold the lock and a destroyed mutex are UB.

**The lock resource** (`lockRes pL Rp tok`) is the library's (`FVM.SyncObjects.Lock.res`,
`SyncObjects/Lock.lean`) over the `i32` points-to at `pL` (`pt32`, whose laws are `pt32Laws`):
free, the word `0` in full beside the protected resource `Rp`; or held by thread `n`, half of the
word at `ownerWord n` beside `n`'s **token** `tok n`. The holder owns the other half beside `Rp`
(`heldRes`). A thread trying the lock owns its own token; when two copies of a token cannot
coexist (`hexcl`), the lock it finds is not held by itself, so a relock is excluded with no ghost
state. A failing compare-exchange needs only the shared half of the word (`rmw_localG` at any
permission when the update writes nothing).

* `triple_lockF`: from the lock resource beside the thread's token (and the rest `F` of what it
  owns), either the lock taken (the resource held by the thread, its half of the word with `Rp`
  owned) or the thread blocked on a condition, everything as it was; `triple_lock` without `F`.
* `triple_unlockF`: from the lock resource beside the thread's `heldRes` (and `F`), the lock
  released, the thread's token back; `triple_unlock` without `F`.
* Both are the library's (`FVM.SyncObjects.Mutex.triple_lockF`, `triple_unlockF`,
  `SyncObjects/Logic.lean`) at the heap's accesses, which do to the word what the library asks
  (`heapSpec`: the triples of `lockCas` and `unlockXchg`, from `rmw_localG`, with their results
  decoded).
* The only error either may reach is an id whose owner word does not fit 32 bits (`ownerErr`,
  `ownerWord?`). Each triple asks that the code fit (`i + 2 < 2 ^ 32`, with any error
  assertion) or that the error assertion allow that error (`hQE`, a disjunction): a client whose
  codes are bounded proves that no fault is reached (`LLVM2Lean/Tests/IR/Concurrency/MutexN.lean`), one
  whose codes are ids the pool chooses allows the error (`LLVM2Lean/Tests/IR/Concurrency/Rmw.lean`).

What relates this to the thread step is said in `LLVM2Lean/Tests/IR/Concurrency/Rmw.lean`: the same library
protocol at the instructions `Inst.exec` runs (`heapOps`, `lockCas_exec`, `unlockXchg_exec`); the
environment frame of the library call is not covered.
-/

namespace LLVM2Lean.IR

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels MemModel MProp
variable {w : Who}

/-! ## Owner words -/

/-- The error of a thread whose id's owner word does not fit 32 bits (`ownerWord?`). -/
def ownerErr : Outcome := .unsupported "a mutex taken by a thread whose id does not fit 32 bits"

theorem syncCasRes_ok (x : BitVec 32) :
    syncCasRes 32 (.agg [syncI32 x, .int 1 (.val 1)]) = pure (x, true) :=
  syncCasRes_agg x true

theorem syncCasRes_fail (x : BitVec 32) :
    syncCasRes 32 (.agg [syncI32 x, .int 1 (.val 0)]) = pure (x, false) :=
  syncCasRes_agg x false

theorem syncInt_i32 (x : BitVec 32) : syncInt 32 (syncI32 x) = pure x := by
  simp [syncInt, syncI32]

/-! ## The lock resource -/

/-- **The laws of the `i32` points-to at `pL`**: two halves make the whole (`pt32_halves`), two
owners agree (`pt32_agree`), a full owner of its first cell excludes any other owner. -/
theorem pt32Laws (pL : Ptr) : FVM.SyncObjects.WordLaws (fun q x => pt32 q pL x) where
  halves x := pt32_halves pL x
  agree h := pt32_agree h
  excl h := sep_full_excl (fun _ hc => full_sep_l cell32_full hc)
    (fun _ hc => ⟨_, hasCell_sep_l (cell32_has (loc32_mem pL)) hc⟩) h

/-- **The lock resource** of the mutex whose word is at `pL`, protecting `Rp`, with the token
`tok n` of the thread whose owner code is `n` (`FVM.SyncObjects.Lock.res` at `pt32`): free, the word
`0` in full beside `Rp`; or held by thread `n`, half of the word at `ownerWord n` beside `n`'s
token. -/
def lockRes (pL : Ptr) (Rp : LProp) (tok : Nat → LProp) : LProp :=
  FVM.SyncObjects.Lock.res (fun q x => pt32 q pL x) Rp tok

/-- What the holder `n` of the lock owns: its half of the word beside the protected resource. -/
abbrev heldRes (pL : Ptr) (n : Nat) (Rp : LProp) : LProp :=
  FVM.SyncObjects.Lock.held (fun q x => pt32 q pL x) n Rp

theorem lockRes_free {pL : Ptr} {Rp : LProp} {tok : Nat → LProp} :
    ∀ r, (pt32 Perm.full pL 0 ∗ Rp) r → lockRes pL Rp tok r :=
  fun _ h => .inl h

theorem lockRes_held {pL : Ptr} {Rp : LProp} {tok : Nat → LProp} {n : Nat} (hn : n + 2 < 2 ^ 32) :
    ∀ r, (pt32 Perm.half pL (ownerWord n) ∗ tok n) r → lockRes pL Rp tok r :=
  fun _ h => .inr ⟨n, hn, h⟩

/-! ## The accesses -/

section Triples

variable {pL : Ptr} {Φ : Glob → Prop} {QE : HEAssn} {D : DivPost Event}

/-- **The owner word** of thread `i`: `ownerWord i` when it fits 32 bits, or else the error
`ownerErr`, which `QE` then allows (`hQE`): the library's `FVM.SyncObjects.triple_owner` on the heap. -/
theorem triple_owner (i : Nat) (P : HAssn) (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE ownerErr s h r) :
    LTriple heapL (ownerWord? i) P
      (fun w o s h r => (i + 2 < 2 ^ 32 ∧ w = ownerWord i) ∧ P o s h r) QE D :=
  FVM.SyncObjects.triple_owner i P hQE

/-- **The compare-exchange on a free lock** writes the owner word `w`. -/
theorem triple_casFree (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (w : BitVec 32) (F : LProp) :
    LTriple heapL (lockCas pL w) (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 Perm.full pL 0 ∗ F) r)
      (fun v _ s _ r => v = .agg [syncI32 0, .int 1 (.val 1)] ∧
        (onGlob Φ (heapL.get s) ∧ (pt32 Perm.full pL w ∗ F) r)) QE D := by
  rw [lockCas_eq]
  exact triple_rmw32 hΦ _ _ (some (syncI32 w)) (fun v hv => by cases hv; rfl) Perm.full
    (fun _ => rfl) 0 w rfl (fun g => (cmpxchgUpd_int 32 _ 0 0 w).trans (by simp [syncI32])) F

/-- **The compare-exchange on a held lock** (the word `x ≠ 0`, at any permission) writes nothing
and reads `x`. -/
theorem triple_casHeld (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (w x : BitVec 32) (hx : x ≠ 0)
    (q : Perm) (F : LProp) :
    LTriple heapL (lockCas pL w) (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 q pL x ∗ F) r)
      (fun v _ s _ r => v = .agg [syncI32 x, .int 1 (.val 0)] ∧
        (onGlob Φ (heapL.get s) ∧ (pt32 q pL x ∗ F) r)) QE D := by
  rw [lockCas_eq]
  exact triple_rmw32 hΦ _ _ none (fun v hv => by cases hv) q (fun h => by cases h) x x rfl
    (fun g => (cmpxchgUpd_int 32 _ x 0 w).trans (by simp [syncI32]; exact hx)) F

/-- **The exchange of a release** reads `x` and writes `0`. -/
theorem triple_xchg (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (x : BitVec 32) (F : LProp) :
    LTriple heapL (unlockXchg pL) (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 Perm.full pL x ∗ F) r)
      (fun v _ s _ r => v = syncI32 x ∧ (onGlob Φ (heapL.get s) ∧ (pt32 Perm.full pL 0 ∗ F) r))
      QE D := by
  rw [unlockXchg_eq]
  exact triple_rmw32 hΦ _ _ (some (syncI32 0)) (fun v hv => by cases hv; rfl) Perm.full
    (fun _ => rfl) x 0 rfl (fun g => rmwIntUpd_xchg _ _ _ _) F

/-- **The heap's accesses do to the lock word at `pL` what the library asks**
(`FVM.SyncObjects.Mutex.Spec`), for any owner code `n` (`heapOps n`), through `heapL`, keeping the
guard `Φ` on the global part: the compare-exchange (`lockCas`, `heapOps_cas`) and the exchange
(`unlockXchg`, `heapOps_xchg`) with their results decoded (`syncCasRes_ok`, `syncCasRes_fail`, `syncInt_i32`). -/
theorem heapSpec {n : Nat} (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) :
    FVM.SyncObjects.Mutex.Spec heapL (heapOps n) pL (fun q x => pt32 q pL x)
      (fun s => onGlob Φ (heapL.get s)) QE D where
  casFree w F := by
    rw [heapOps_cas]
    refine LTriple.bind (triple_casFree hΦ w F) fun v => LTriple.pure_pre fun hv => ?_
    subst hv
    rw [heapOps_casRes, syncCasRes_ok]
    exact LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩
  casHeld w x hx p F := by
    rw [heapOps_cas]
    refine LTriple.bind (triple_casHeld hΦ w x hx p F) fun v => LTriple.pure_pre fun hv => ?_
    subst hv
    rw [heapOps_casRes, syncCasRes_fail]
    exact LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩
  xchg x F := by
    rw [heapOps_xchg]
    refine LTriple.bind (triple_xchg hΦ x F) fun v => LTriple.pure_pre fun hv => ?_
    subst hv
    rw [heapOps_int, syncInt_i32]
    exact LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩

variable {Rp : LProp} {tok : Nat → LProp}

/-- **Taking the lock**, by thread `i` owning its token, which excludes a second copy of itself,
beside the rest `F` of what it owns: free, it takes the lock, the lock resource now held by `i` and
`i` owning `heldRes`; held by another, it blocks on a condition with everything as it was. The code
fits 32 bits, or the error assertion allows the error (`hQE`). The library's
`FVM.SyncObjects.Mutex.triple_lockF` at the heap's accesses for the code `i` (`heapSpec`, `pt32Laws`),
whose owner code is `i` at any id (`heapOps_owner`). -/
@[lspec]
theorem triple_lockF {C R : Type} (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (i : Nat)
    (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE ownerErr s h r) (hexcl : ∀ r, (tok i ∗ tok i) r → False)
    (F : LProp) (retry next : C) :
    LTriple heapL (mutexLockH i pL retry next : M (Next St Heap C R))
      (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ (tok i ∗ F)) r)
      (fun nx _ s _ r => onGlob Φ (heapL.get s) ∧ i + 2 < 2 ^ 32 ∧
        ((nx = .cont next ∧ (lockRes pL Rp tok ∗ (heldRes pL i Rp ∗ F)) r) ∨
          ∃ q, nx = .block (.cond q retry) ∧ (lockRes pL Rp tok ∗ (tok i ∗ F)) r)) QE D :=
  FVM.SyncObjects.Mutex.triple_lockF (Rp := Rp) (heapSpec (n := i) hΦ) (pt32Laws pL) Tid.root hQE hexcl
    F retry next

/-- **Releasing the lock**, by its holder `i`, beside the rest `F` of what it owns: the word back
to `0` in full beside the protected resource, the lock resource free, `i`'s token back to it. The
code fits 32 bits, or the error assertion allows the error (`hQE`). The library's
`FVM.SyncObjects.Mutex.triple_unlockF` at the heap's accesses for the code `i`, then on at `next`. -/
@[lspec]
theorem triple_unlockF {C R : Type} (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (i : Nat)
    (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE ownerErr s h r) (F : LProp) (next : C) :
    LTriple heapL (mutexUnlockH i pL next : M (Next St Heap C R))
      (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ (heldRes pL i Rp ∗ F)) r)
      (fun nx _ s _ r => nx = .cont next ∧
        (onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ (tok i ∗ F)) r)) QE D :=
  LTriple.bind (FVM.SyncObjects.Mutex.triple_unlockF (Rp := Rp) (tok := tok) (heapSpec (n := i) hΦ)
    (pt32Laws pL) Tid.root hQE F) fun _ => LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩

/-- `triple_lockF` with nothing beside the token. -/
theorem triple_lock {C R : Type} (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (i : Nat)
    (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE ownerErr s h r) (hexcl : ∀ r, (tok i ∗ tok i) r → False)
    (retry next : C) :
    LTriple heapL (mutexLockH i pL retry next : M (Next St Heap C R))
      (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ tok i) r)
      (fun nx _ s _ r => onGlob Φ (heapL.get s) ∧ i + 2 < 2 ^ 32 ∧
        ((nx = .cont next ∧ (lockRes pL Rp tok ∗ heldRes pL i Rp) r) ∨
          ∃ q, nx = .block (.cond q retry) ∧ (lockRes pL Rp tok ∗ tok i) r)) QE D :=
  (triple_lockF (Rp := Rp) hΦ i hQE hexcl emp retry next).conseq
    (fun _ _ _ _ ⟨hg, hr⟩ => ⟨hg, by rw [sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hg, hi, hr⟩ => ⟨hg, hi, by simpa only [sep_emp] using hr⟩) fun _ _ _ _ h => h

/-- `triple_unlockF` with nothing beside `heldRes`. -/
theorem triple_unlock {C R : Type} (hΦ : ∀ g, Φ g → AccessOK g pL 4 4 .write) (i : Nat)
    (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE ownerErr s h r) (next : C) :
    LTriple heapL (mutexUnlockH i pL next : M (Next St Heap C R))
      (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ heldRes pL i Rp) r)
      (fun nx _ s _ r => nx = .cont next ∧ (onGlob Φ (heapL.get s) ∧ (lockRes pL Rp tok ∗ tok i) r))
      QE D :=
  (triple_unlockF (Rp := Rp) (tok := tok) hΦ i hQE emp next).conseq
    (fun _ _ _ _ ⟨hg, hr⟩ => ⟨hg, by rw [sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨e, hg, hr⟩ => ⟨e, hg, by rw [sep_emp] at hr; exact hr⟩) fun _ _ _ _ h => h

end Triples

end LLVM2Lean.IR
