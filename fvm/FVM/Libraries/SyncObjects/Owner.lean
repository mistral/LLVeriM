import FVM.Libraries.SyncObjects.Ops
import FVM.Core.Effects.TickRead

/-!
# Owner words

A mutex's lock word and a guard's claim record the thread that holds them: `0` when free, and
`i + 1` (`ownerWord i`) while the thread whose owner code is `i` holds it, so that taking,
releasing and checking an object are one access each. The code is the language's numbering of its
threads (`SyncOps.owner`): the protocols take a thread's id (`Tid`) and ask the instance for its
code, a function of the id that the language chooses: the code of the id (`Tid.enc`) runs out at a
depth of seven, and a numbering that spends fewer bits per level goes deeper. `destroyedWord` (all
ones) marks a destroyed mutex or condition variable.

A thread's owner word exists when it fits 32 bits and is neither `0` nor `destroyedWord`
(`i + 2 < 2 ^ 32`, so `i + 1 ≤ 2 ^ 32 - 2`); otherwise taking an object is outside the model
(`ownerWord?`). So `destroyedWord` is no thread's owner word (`ownerWord_ne_destroyed`), though it
is `ownerWord (2 ^ 32 - 2)`: that code is the first one `ownerWord?` refuses.
-/

namespace FVM.SyncObjects

open FVM

/-- **The owner word of thread `i`**, the lock word of a mutex it holds: `i + 1`; `0` is a free
mutex. -/
def ownerWord (i : Nat) : BitVec 32 := BitVec.ofNat 32 (i + 1)

/-- The word of a destroyed mutex or condition variable, all ones: no owner word `ownerWord?`
gives (`ownerWord_ne_destroyed`), and never the counter of an initialised condition variable,
which starts even and moves by `2` (`Cond.signal`). -/
def destroyedWord : BitVec 32 := BitVec.allOnes 32

/-- What taking an object is when the thread's owner code (`SyncOps.owner`, the language's
numbering) has no owner word: outside the model. -/
def ownerUnsupported : String := "a mutex taken by a thread whose id does not fit 32 bits"

/-- The owner word of the thread whose owner code is `i`, when it is one: a code whose word would
wrap onto `0` or `destroyedWord` is `unsupported` (`ownerUnsupported`). -/
def ownerWord? {ε σ E : Type} [SyncErr ε] (i : Nat) : SemM ε σ E (BitVec 32) := do
  unless i + 2 < 2 ^ 32 do throw (SyncErr.unsupported ownerUnsupported)
  return ownerWord i

theorem ownerWord_toNat {n : Nat} (h : n + 2 < 2 ^ 32) : (ownerWord n).toNat = n + 1 := by
  simp only [ownerWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem ownerWord_ne_zero {n : Nat} (h : n + 2 < 2 ^ 32) : ownerWord n ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [ownerWord_toNat h] at this
  simp at this

theorem ownerWord_ne_destroyed {n : Nat} (h : n + 2 < 2 ^ 32) : ownerWord n ≠ destroyedWord := by
  intro e
  have := congrArg BitVec.toNat e
  rw [ownerWord_toNat h] at this
  simp [destroyedWord] at this
  omega

theorem ownerWord_inj {n n' : Nat} (h : n + 2 < 2 ^ 32) (h' : n' + 2 < 2 ^ 32)
    (e : ownerWord n = ownerWord n') : n = n' := by
  have := congrArg BitVec.toNat e
  rw [ownerWord_toNat h, ownerWord_toNat h'] at this
  omega

/-- `ownerWord?` reads no oracle. -/
theorem ownerWord?_tickRead {ε σ E : Type} [SyncErr ε] [HasTicks σ] (i : Nat) :
    TickRead (ownerWord? (ε := ε) (σ := σ) (E := E) i) := by
  unfold ownerWord?
  dsimp only
  split <;> first
    | exact TickRead.pure _
    | exact TickRead.throw _
    | exact TickRead.bind (TickRead.throw _) fun _ => TickRead.pure _
    | exact TickRead.bind (TickRead.pure _) fun _ => TickRead.pure _

end FVM.SyncObjects
