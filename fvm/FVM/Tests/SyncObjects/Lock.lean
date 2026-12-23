import FVM.Libraries.SyncObjects.Lock

/-!
# Tests of the lock resource (`FVM/Libraries/SyncObjects/Lock.lean`) at a second points-to

The lock word as one cell of the memory layer's resources (`cellPt`), holding the word's value as a
natural number: its laws (`cellWordLaws`), and the lock resource over it, found free or held by
another thread, and released by its holder.
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Lock

open FVM FVM.Memory FVM.Concurrency MProp

/-- Resources over cells `Nat × Nat` holding natural numbers. -/
abbrev MP := MProp Nat (Nat × Nat) Nat Nat

/-- The word at cell `l`, at share `q`, holding `x`. -/
def wordPt (l : Nat × Nat) : Perm → BitVec 32 → MP := fun q x => cellPt l q x.toNat

theorem cellPt_has {l : Nat × Nat} {q : Perm} {v : Nat} :
    ∀ a : Res Nat (Nat × Nat) Nat Nat, cellPt l q v a → HasCell l v a :=
  fun _ h => ⟨q, h.1⟩

theorem cellPt_halves (l : Nat × Nat) (v : Nat) :
    (cellPt l Perm.half v ∗ cellPt l Perm.half v : MP) = cellPt l Perm.full v := by
  funext r; apply propext
  constructor
  · rintro ⟨a, b, hj, ⟨ha₁, ha₂, ha₃⟩, ⟨hb₁, hb₂, hb₃⟩⟩
    refine ⟨?_, fun k hk => ?_, fun k => ?_⟩
    · have := hj.1 l
      rw [ha₁, hb₁] at this
      obtain ⟨-, s, hs, hr⟩ := this
      rw [hr, show s = Perm.full from Perm.ext (by rw [hs, ← Perm.half_add_half])]
    · have := hj.1 k; rw [ha₂ k hk, hb₂ k hk] at this; exact this
    · have := hj.2 k; rw [ha₃ k, hb₃ k] at this; exact this
  · rintro ⟨h₁, h₂, h₃⟩
    let a : Res Nat (Nat × Nat) Nat Nat :=
      ⟨fun k => if k = l then some (Perm.half, v) else none, fun _ => none⟩
    have ha : cellPt l Perm.half v a :=
      ⟨by simp [a], fun k hk => by simp [a, hk], fun _ => rfl⟩
    refine ⟨a, a, ⟨fun k => ?_, fun k => ?_⟩, ha, ha⟩
    · by_cases hk : k = l
      · subst hk; simp only [a, ite_true, h₁]; exact EJoin.half_half
      · simp only [a, hk, ite_false, h₂ k hk]; rfl
    · simp only [a, h₃ k]; rfl

/-- **The laws of the word at a cell.** -/
theorem cellWordLaws (l : Nat × Nat) : WordLaws (wordPt l) where
  halves x := cellPt_halves l x.toNat
  agree h := BitVec.eq_of_toNat_eq (hasCell_agree
    (hasCell_sep_l (fun _ ha => hasCell_sep_l cellPt_has ha) h)
    (hasCell_sep_r (fun _ hb => hasCell_sep_l cellPt_has hb) h))
  excl h := sep_full_excl (l := l) (fun _ ha => full_sep_l (fun _ h => ⟨_, h.1⟩) ha)
    (fun _ hb => ⟨_, hasCell_sep_l cellPt_has hb⟩) h

/-- A thread owning its token finds the lock at cell `l` free or held by another thread. -/
example {l : Nat × Nat} {Rp F : MP} {tok : Nat → MP} {r : Res Nat (Nat × Nat) Nat Nat}
    {o : Orc} (hexcl : ∀ r, (tok 3 ∗ tok 3) r → False)
    (h : (Lock.res (wordPt l) Rp tok ∗ (tok 3 ∗ F)) r) :
    ∃ a, Lock.pre (σ := Unit) (E := Nat) (wordPt l) Rp tok (fun _ => True) 3 F a o () [] r :=
  Lock.find hexcl ⟨trivial, h⟩

/-- The holder of a lock at cell `l` releases it: the word whole, at its owner word. -/
example {l : Nat × Nat} {Rp F : MP} {tok : Nat → MP} {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (Lock.res (wordPt l) Rp tok ∗ (Lock.held (wordPt l) 5 Rp ∗ F)) r) :
    (wordPt l Perm.full (ownerWord 5) ∗ ((tok 5 ∗ Rp) ∗ F)) r :=
  Lock.release (cellWordLaws l) (by decide) h

end FVM.Tests.SyncObjects.Lock
