import FVM.Libraries.SyncObjects.Logic
import FVM.Tests.SyncObjects.Lock
import FVM.Tests.Concurrency.PoolLogic.Logic

/-!
# The lock's triples on the memory layer's toy (`FVM/Libraries/SyncObjects/Logic.lean`)

An instance of the lock's specification on the memory layer's toy
(`FVM.Tests.Core.Memory.Toy`, cells of naturals), its accesses made of the toy's loads and stores in
one step (`A`), the word a cell holding its value (`FVM.Tests.SyncObjects.Lock.wordPt`). The toy's
loads and stores give the accesses' triples (`spec`), so the library's lock and unlock triples hold
of it (`triple_lock_toy`, `triple_unlock_toy`), and the release's gives the toy's unlock that
returns a status, at its default kind (`triple_unlockStatus_toy`).
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Logic

open Lean.Order FVM FVM.Memory FVM.Concurrency MProp
open FVM.Tests.Core.Memory.Toy (TM TErr TOp)
open FVM.Tests.Core.Memory.Bridge (load_localG)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP store_fr load_fr)
open FVM.Tests.SyncObjects.Lock (wordPt cellWordLaws)

/-- The toy has no "outside the model": its owner word that does not fit traps. -/
instance : SyncErr TErr where
  ub := .ub
  unsupported _ := .trap

/-- A toy access. -/
abbrev tacc {β : Type} (o : TOp β) : SemM TErr TM Nat β := FVM.Tests.Concurrency.Pool.Toy.acc o

/-- **The toy's accesses**: a compare-exchange or a read-modify-write is a load and a store in one
step; the value read and whether it wrote. A thread's owner code is its id's (`Tid.enc`). -/
def A : SyncOps TErr TM Nat TM (Nat × Nat) (Nat × Bool) where
  acc a := match a with
    | .cas _ q x y _ _ => do
      let v ← tacc (.load q)
      if v = x.toNat then
        tacc (.store q y.toNat)
        return (v, true)
      else return (v, false)
    | .rmw op w q x _ => do
      let v ← tacc (.load q)
      let n : BitVec w := match op with
        | .xchg => x
        | .add => BitVec.ofNat w v + x
        | .sub => BitVec.ofNat w v - x
      tacc (.store q n.toNat)
      return (v, true)
    | .load _ q _ => do return (← tacc (.load q), true)
    | .store _ q x _ => do
      tacc (.store q x.toNat)
      return (0, true)
  int w v := pure (BitVec.ofNat w v.1)
  casRes w v := pure (BitVec.ofNat w v.1, v.2)
  wordAt _ m q := m.cell q
  tag q := pure (BitVec.ofNat 64 q.2)
  owner t := t.enc

/-- A load of a cell owned at any share, with a frame `F`. -/
theorem load_at (l : Nat × Nat) (p : Perm) (x : Nat) (F : MP)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (tacc (.load l)) (fun _ _ _ r => (cellPt l p x ∗ F) r)
      (fun v _ _ _ r => v = x ∧ (cellPt l p x ∗ F) r) QE D := by
  have h := (LTriple.memOp (L := L) (ι := id) (E := Nat) (D := D)
    (QE := fun _ _ _ _ => False) (load_localG l p x) (fun _ _ _ => True)
    (fun _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · rintro v _ _ _ r ⟨a, b, hab, hF, -, hv, hc⟩
    exact ⟨hv, b, a, hab.comm, hc, hF⟩
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

theorem ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

/-- **The toy's accesses do to a word what the library asks.** -/
theorem spec (q : Nat × Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    Mutex.Spec L A q (wordPt q) (fun _ => True) QE D where
  casFree w F := by
    simp only [A, bind_assoc]
    refine LTriple.bind ((load_fr q 0 F QE D).pre fun _ _ _ _ h => h.2) fun v =>
      LTriple.pure_pre fun hv => ?_
    subst hv
    simp only [show (0 : BitVec 32).toNat = 0 from rfl, ↓reduceIte, bind_assoc, pure_bind]
    refine LTriple.bind ((store_fr q _ F QE D).pre fun _ _ _ _ h => ⟨0, h⟩) fun _ => ?_
    exact LTriple.ret fun _ _ _ _ h => ⟨rfl, trivial, h⟩
  casHeld w x hx p F := by
    simp only [A, bind_assoc]
    refine LTriple.bind ((load_at q p x.toNat F QE D).pre fun _ _ _ _ h => h.2) fun v =>
      LTriple.pure_pre fun hv => ?_
    subst hv
    have h0 : ¬ x.toNat = (0 : BitVec 32).toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
    simp only [h0, ↓reduceIte, pure_bind]
    exact LTriple.ret fun _ _ _ _ h => ⟨by simp only [ofNat_toNat], trivial, h⟩
  xchg x F := by
    simp only [A, bind_assoc]
    refine LTriple.bind ((load_fr q x.toNat F QE D).pre fun _ _ _ _ h => h.2) fun v =>
      LTriple.pure_pre fun hv => ?_
    subst hv
    refine LTriple.bind ((store_fr q _ F QE D).pre fun _ _ _ _ h => ⟨x.toNat, h⟩) fun _ => ?_
    simp only [pure_bind]
    exact LTriple.ret fun _ _ _ _ h => ⟨by simp only [ofNat_toNat], trivial, h⟩

variable {q : Nat × Nat} {Rp : MP} {tok : Nat → MP}
  {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}

/-- **Taking the toy's lock**, by the library's triple. -/
theorem triple_lock_toy (i : Tid) (hi : A.owner i + 2 < 2 ^ 32)
    (hexcl : ∀ r, (tok (A.owner i) ∗ tok (A.owner i)) r → False) (F : MP) (retry next : Unit) :
    LTriple L (Mutex.lock A i q (fun _ => pure (.cont next)) retry :
      SemM TErr TM Nat (Next TM TM Unit Nat))
      (fun _ _ _ r => True ∧ (Lock.res (wordPt q) Rp tok ∗ (tok (A.owner i) ∗ F)) r)
      (fun nx _ _ _ r => True ∧ A.owner i + 2 < 2 ^ 32 ∧
        ((nx = .cont next ∧
            (Lock.res (wordPt q) Rp tok ∗ (Lock.held (wordPt q) (A.owner i) Rp ∗ F)) r) ∨
          ∃ p, nx = .block (.cond p retry) ∧
            (Lock.res (wordPt q) Rp tok ∗ (tok (A.owner i) ∗ F)) r))
      QE D :=
  Mutex.triple_lockF (spec q QE D) (cellWordLaws q) i (.inl hi) hexcl F retry next

/-- **Releasing the toy's lock**, by the library's triple. -/
theorem triple_unlock_toy (i : Tid) (hi : A.owner i + 2 < 2 ^ 32) (F : MP) :
    LTriple L (Mutex.unlock A i q)
      (fun _ _ _ r =>
        True ∧ (Lock.res (wordPt q) Rp tok ∗ (Lock.held (wordPt q) (A.owner i) Rp ∗ F)) r)
      (fun _ _ _ _ r => True ∧ (Lock.res (wordPt q) Rp tok ∗ (tok (A.owner i) ∗ F)) r) QE D :=
  Mutex.triple_unlockF (spec q QE D) (cellWordLaws q) i (.inl hi) F

/-- A layout for the call that returns a status, which the default kind reads nothing of. -/
def lay : Layout (Nat × Nat) where
  claim := id
  waiters := id
  bound := id
  users := id
  owner := id
  holders := id
  ebusy := 16
  marked := id

/-- **Releasing the toy's lock by the call that returns a status**: at the default kind, the toy's,
it is the release, then `0` (`Mutex.unlockStatus_posixDefault`), so the release's triple gives
it. -/
theorem triple_unlockStatus_toy (i : Tid) (hi : A.owner i + 2 < 2 ^ 32) (F : MP) (next : Unit) :
    LTriple L (Mutex.unlockStatus A lay i q (fun _ => next) fun _ => pure (.cont next) :
      SemM TErr TM Nat (Next TM TM Unit Nat))
      (fun _ _ _ r =>
        True ∧ (Lock.res (wordPt q) Rp tok ∗ (Lock.held (wordPt q) (A.owner i) Rp ∗ F)) r)
      (fun nx _ _ _ r =>
        nx = .cont next ∧ True ∧ (Lock.res (wordPt q) Rp tok ∗ (tok (A.owner i) ∗ F)) r)
      QE D := by
  rw [Mutex.unlockStatus_posixDefault rfl]
  exact LTriple.bind (triple_unlock_toy i hi F) fun _ => LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩

end FVM.Tests.SyncObjects.Logic
