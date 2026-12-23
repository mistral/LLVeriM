import FVM.Libraries.SyncObjects.Lock
import FVM.Libraries.SyncObjects.Mutex
import FVM.Core.Memory.VCGen

/-!
# The mutex in the pool's program logic: taking and releasing the lock resource

In the pool logic (docs: pool logic, "The shared resource"), with the blocking reason
`Wait.cond`, over any memory model and lens. The lock is `Mutex.lock` and `Mutex.unlock` at an
instance's accesses: its word, owned through a word points-to `pt` (`WordLaws`), is `0` when free
and `ownerWord n` while thread `n` holds it. What the library asks of the instance is what the two
accesses do to the word (`Mutex.Spec`): a compare-exchange on a free word writes the owner word; on
a held word, owned at any permission, it writes nothing and reads the word; an exchange reads the
word and writes `0`; each keeps a fact `G` on the state.

* `triple_owner`: the owner word, or the error of one that does not fit, which `QE` then allows.
* `Mutex.triple_lockF`: from the lock resource (`Lock.res`) beside the thread's token (and the rest
  `F` of what it owns), either the lock taken (the resource held by the thread, its half of the word
  with the protected resource owned, `Lock.held`) or the thread blocked on a condition, everything
  as it was; `Mutex.triple_lock` without `F`.
* `Mutex.triple_unlockF`: from the lock resource beside the thread's `Lock.held` (and `F`), the
  lock released, the thread's token back; `Mutex.triple_unlock` without `F`.

A relock is excluded by the token, a resource of which two copies cannot coexist, with no ghost
state (`Lock.find`). So the triples assume no kind (`MutexKind`): taking never reads it, and the
release is `Mutex.unlock`, which reads none. `Mutex.lockByKind` is that lock at every kind but the
one that checks no owner, and `Mutex.unlockStatus` that release at the default and normal kinds
(`Mutex.lockByKind_of_ne`, `Mutex.unlockStatus_of_unlock`); an error-checking mutex's
release, a compare-exchange, and the steps of a mutex that checks no owner, which also write glibc's
owner field and count of holders, are not covered. Each triple asks that the thread's owner code
(`SyncOps.owner`) fit (`A.owner i + 2 < 2 ^ 32`, with any error assertion) or that the error
assertion allow the owner word's error (`hQE`, a disjunction).
-/

namespace FVM.SyncObjects

open Lean.Order FVM FVM.Memory FVM.Concurrency MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {ε σ E μw P V σ' C R : Type} [SyncErr ε]
  {L : Lens σ μ} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **The owner word** of thread `i`: `ownerWord i` when it fits 32 bits, or else the error
`SyncErr.unsupported ownerUnsupported`, which `QE` then allows (`hQE`). -/
@[lspec]
theorem triple_owner (i : Nat) (Pr : SAssn Blk Loc Cell Info σ E)
    (hQE : i + 2 < 2 ^ 32 ∨ ∀ s h r, QE (SyncErr.unsupported ownerUnsupported) s h r) :
    LTriple L (ownerWord? i : SemM ε σ E (BitVec 32)) Pr
      (fun w o s h r => (i + 2 < 2 ^ 32 ∧ w = ownerWord i) ∧ Pr o s h r) QE D := by
  by_cases hi : i + 2 < 2 ^ 32
  · have e : (ownerWord? i : SemM ε σ E (BitVec 32)) = pure (ownerWord i) := by
      simp [ownerWord?, hi]
    rw [e]
    exact LTriple.ret fun _ _ _ _ h => ⟨⟨hi, rfl⟩, h⟩
  · unfold ownerWord?
    simp only [hi, ↓reduceIte]
    exact LTriple.bind (Q := fun _ _ _ _ _ => False)
      (LTriple.throw _ fun _ s h r _ => hQE.resolve_left hi s h r) fun _ =>
        LTriple.of_false fun _ _ _ _ h => h

/-- **What the lock's two accesses do to its word at `q`**, owned through `pt`, through the lens
`L`, each keeping the fact `G` on the state: the compare-exchange from `0` to an owner word `w` on
a free word writes `w`; on a word `x ≠ 0` owned at any permission it writes nothing and reads `x`;
the
exchange with `0` reads the word and writes `0`. -/
structure Mutex.Spec (L : Lens σ μ) (A : SyncOps ε σ E μw P V) (q : P)
    (pt : Perm → BitVec 32 → MProp Blk Loc Cell Info) (G : σ → Prop)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) : Prop where
  /-- the compare-exchange on a free word -/
  casFree : ∀ (w : BitVec 32) (F : MProp Blk Loc Cell Info),
    LTriple L (A.acc (.cas 32 q 0 w .acquire .acquire) >>= A.casRes 32)
      (fun _ s _ r => G s ∧ (pt Perm.full 0 ∗ F) r)
      (fun res _ s _ r => res = (0, true) ∧ G s ∧ (pt Perm.full w ∗ F) r) QE D
  /-- the compare-exchange on a held word -/
  casHeld : ∀ (w x : BitVec 32), x ≠ 0 → ∀ (p : Perm) (F : MProp Blk Loc Cell Info),
    LTriple L (A.acc (.cas 32 q 0 w .acquire .acquire) >>= A.casRes 32)
      (fun _ s _ r => G s ∧ (pt p x ∗ F) r)
      (fun res _ s _ r => res = (x, false) ∧ G s ∧ (pt p x ∗ F) r) QE D
  /-- the exchange of a release -/
  xchg : ∀ (x : BitVec 32) (F : MProp Blk Loc Cell Info),
    LTriple L (A.acc (.rmw .xchg 32 q 0 .release) >>= A.int 32)
      (fun _ s _ r => G s ∧ (pt Perm.full x ∗ F) r)
      (fun res _ s _ r => res = x ∧ G s ∧ (pt Perm.full 0 ∗ F) r) QE D

section Triples

variable {A : SyncOps ε σ E μw P V} {q : P}
  {pt : Perm → BitVec 32 → MProp Blk Loc Cell Info} {G : σ → Prop}
  {Rp : MProp Blk Loc Cell Info} {tok : Nat → MProp Blk Loc Cell Info}

/-- **Taking the lock**, by thread `i` owning the token of its owner code (`SyncOps.owner`), which
excludes a second copy of itself, beside the rest `F` of what it owns: free, it takes the lock, the
lock resource now held by `i` and `i` owning `Lock.held`; held by another, it blocks on a condition
with everything as it was. The code fits 32 bits, or the error assertion allows the error
(`hQE`). -/
@[lspec]
theorem Mutex.triple_lockF (hA : Mutex.Spec L A q pt G QE D) (hw : WordLaws pt) (i : Tid)
    (hQE : A.owner i + 2 < 2 ^ 32 ∨ ∀ s h r, QE (SyncErr.unsupported ownerUnsupported) s h r)
    (hexcl : ∀ r, (tok (A.owner i) ∗ tok (A.owner i)) r → False) (F : MProp Blk Loc Cell Info)
    (retry next : C) :
    LTriple L (Mutex.lock A i q (fun _ => pure (.cont next)) retry :
      SemM ε σ E (Next σ' μw C R))
      (fun _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ (tok (A.owner i) ∗ F)) r)
      (fun nx _ s _ r => G s ∧ A.owner i + 2 < 2 ^ 32 ∧
        ((nx = .cont next ∧ (Lock.res pt Rp tok ∗ (Lock.held pt (A.owner i) Rp ∗ F)) r) ∨
          ∃ p, nx = .block (.cond p retry) ∧
            (Lock.res pt Rp tok ∗ (tok (A.owner i) ∗ F)) r)) QE D := by
  unfold Mutex.lock
  simp only [← bind_assoc]
  refine LTriple.bind (triple_owner (A.owner i) _ hQE) fun w =>
    LTriple.pure_pre fun ⟨hi, hw'⟩ => ?_
  subst hw'
  refine (LTriple.exists (P := Lock.pre pt Rp tok G (A.owner i) F) fun a => ?_).pre
    fun _ _ _ _ hr => Lock.find hexcl hr
  cases a with
  | none =>
    refine LTriple.bind (hA.casFree (ownerWord (A.owner i)) (Rp ∗ (tok (A.owner i) ∗ F)))
      fun res => LTriple.pure_pre fun hres => ?_
    subst hres
    simp only [Mutex.lockThen, ite_true]
    refine LTriple.ret fun _ _ _ r ⟨hg, hr⟩ => ⟨hg, hi, .inl ⟨rfl, ?_⟩⟩
    rw [← hw.halves] at hr
    have h' : ((pt Perm.half (ownerWord (A.owner i)) ∗ tok (A.owner i)) ∗
        ((pt Perm.half (ownerWord (A.owner i)) ∗ Rp) ∗ F)) r := sep_ac (by ac_rfl) hr
    exact sep_mono_l (Lock.res_held hi) h'
  | some m =>
    refine LTriple.pure_pre fun ⟨hm, hmi⟩ => ?_
    refine LTriple.bind (hA.casHeld (ownerWord (A.owner i)) (ownerWord m) (ownerWord_ne_zero hm)
      Perm.half (tok m ∗ (tok (A.owner i) ∗ F))) fun res => LTriple.pure_pre fun hres => ?_
    subst hres
    have h1 : ownerWord m ≠ ownerWord (A.owner i) := fun e => hmi (ownerWord_inj hm hi e)
    simp only [Mutex.lockThen, Mutex.blockOn, Bool.false_eq_true, ite_false, beq_iff_eq, h1,
      ownerWord_ne_destroyed hm]
    refine LTriple.ret fun _ _ _ r ⟨hg, hr⟩ => ⟨hg, hi, .inr ⟨_, rfl, ?_⟩⟩
    rw [← sep_assoc] at hr
    exact sep_mono_l (Lock.res_held hm) hr

/-- **Releasing the lock**, by its holder `i`, beside the rest `F` of what it owns: the word back
to `0` in full beside the protected resource, the lock resource free, `i`'s token back to it. The
code fits 32 bits, or the error assertion allows the error (`hQE`). -/
@[lspec]
theorem Mutex.triple_unlockF (hA : Mutex.Spec L A q pt G QE D) (hw : WordLaws pt) (i : Tid)
    (hQE : A.owner i + 2 < 2 ^ 32 ∨ ∀ s h r, QE (SyncErr.unsupported ownerUnsupported) s h r)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (Mutex.unlock A i q)
      (fun _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ (Lock.held pt (A.owner i) Rp ∗ F)) r)
      (fun _ _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ (tok (A.owner i) ∗ F)) r) QE D := by
  unfold Mutex.unlock
  simp only [← bind_assoc]
  refine LTriple.bind (triple_owner (A.owner i) _ hQE) fun w =>
    LTriple.pure_pre fun ⟨hi, hw'⟩ => ?_
  subst hw'
  refine LTriple.bind ((hA.xchg (ownerWord (A.owner i)) ((tok (A.owner i) ∗ Rp) ∗ F)).pre
    fun _ _ _ _ ⟨hg, hr⟩ => ⟨hg, Lock.release hw hi hr⟩) fun v =>
      LTriple.pure_pre fun hv => ?_
  subst hv
  simp only [Mutex.unlockCheck, beq_self_eq_true]
  refine LTriple.ret fun _ _ _ r ⟨hg, hr⟩ => ⟨hg, ?_⟩
  have h' : ((pt Perm.full 0 ∗ Rp) ∗ (tok (A.owner i) ∗ F)) r := sep_ac (by ac_rfl) hr
  exact sep_mono_l Lock.res_free h'

/-- `Mutex.triple_lockF` with nothing beside the token. -/
theorem Mutex.triple_lock (hA : Mutex.Spec L A q pt G QE D) (hw : WordLaws pt) (i : Tid)
    (hQE : A.owner i + 2 < 2 ^ 32 ∨ ∀ s h r, QE (SyncErr.unsupported ownerUnsupported) s h r)
    (hexcl : ∀ r, (tok (A.owner i) ∗ tok (A.owner i)) r → False) (retry next : C) :
    LTriple L (Mutex.lock A i q (fun _ => pure (.cont next)) retry :
      SemM ε σ E (Next σ' μw C R))
      (fun _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ tok (A.owner i)) r)
      (fun nx _ s _ r => G s ∧ A.owner i + 2 < 2 ^ 32 ∧
        ((nx = .cont next ∧ (Lock.res pt Rp tok ∗ Lock.held pt (A.owner i) Rp) r) ∨
          ∃ p, nx = .block (.cond p retry) ∧ (Lock.res pt Rp tok ∗ tok (A.owner i)) r))
      QE D :=
  (Mutex.triple_lockF (Rp := Rp) hA hw i hQE hexcl emp retry next).conseq
    (fun _ _ _ _ ⟨hg, hr⟩ => ⟨hg, by rw [sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hg, hi, hr⟩ => ⟨hg, hi, by simpa only [sep_emp] using hr⟩)
    fun _ _ _ _ h => h

/-- `Mutex.triple_unlockF` with nothing beside `Lock.held`. -/
theorem Mutex.triple_unlock (hA : Mutex.Spec L A q pt G QE D) (hw : WordLaws pt) (i : Tid)
    (hQE : A.owner i + 2 < 2 ^ 32 ∨ ∀ s h r, QE (SyncErr.unsupported ownerUnsupported) s h r) :
    LTriple L (Mutex.unlock A i q)
      (fun _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ Lock.held pt (A.owner i) Rp) r)
      (fun _ _ s _ r => G s ∧ (Lock.res pt Rp tok ∗ tok (A.owner i)) r) QE D :=
  (Mutex.triple_unlockF (Rp := Rp) (tok := tok) hA hw i hQE emp).conseq
    (fun _ _ _ _ ⟨hg, hr⟩ => ⟨hg, by rw [sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hg, hr⟩ => ⟨hg, by rw [sep_emp] at hr; exact hr⟩) fun _ _ _ _ h => h

end Triples

end FVM.SyncObjects
