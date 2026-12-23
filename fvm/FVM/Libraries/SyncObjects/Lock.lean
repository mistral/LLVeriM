import FVM.Libraries.SyncObjects.Owner
import FVM.Libraries.Concurrency.PoolLogic.Kit

/-!
# The lock resource: the invariant of a mutex in the pool's program logic

In the pool logic (docs: pool logic, "The shared resource"). A mutex's lock word is the 32-bit
word at one location, owned through a **word assertion** `pt p x` (the word owned at permission
`p`, holding `x`) with three laws (`WordLaws`): two halves make the whole, two owners agree on the
value, and a full owner excludes any other.

**The lock resource** (`Lock.res pt Rp tok`), the resource of the shared invariant: free, the word
`0` in full beside the protected resource `Rp`; or held by thread `n`, half of the word at
`ownerWord n` beside `n`'s **token** `tok n`. The holder owns the other half beside `Rp`
(`Lock.held`), so a release can write the word and knows its value, so the owner check passes. A
thread trying the lock owns its own token; when two copies of a token cannot coexist, the lock it
finds is not held by itself (`Lock.find`), so a relock is excluded with no ghost state. A failing
compare-exchange needs only the shared half of the word.

* `Lock.find`: what a thread trying the lock finds, beside its token: free, or held by another
  thread (`Lock.pre`).
* `Lock.release`: the lock as its holder releases it: the two halves make the word whole.
-/

namespace FVM.SyncObjects

open FVM FVM.Memory FVM.Concurrency MProp

variable {Blk Loc Cell Info : Type}

/-- **The laws of a word assertion** `pt p x`: the 32-bit word at one location, owned at
permission `p`, holding `x`. -/
structure WordLaws (pt : Perm → BitVec 32 → MProp Blk Loc Cell Info) : Prop where
  /-- two halves make the whole -/
  halves : ∀ x, (pt Perm.half x ∗ pt Perm.half x) = pt Perm.full x
  /-- two owners, each beside something, agree on the word -/
  agree : ∀ {q q' : Perm} {x y : BitVec 32} {A B : MProp Blk Loc Cell Info}
    {r : Res Blk Loc Cell Info}, ((pt q x ∗ A) ∗ (pt q' y ∗ B)) r → x = y
  /-- a full owner excludes any other owner -/
  excl : ∀ {q : Perm} {x y : BitVec 32} {A B : MProp Blk Loc Cell Info}
    {r : Res Blk Loc Cell Info}, ((pt Perm.full x ∗ A) ∗ (pt q y ∗ B)) r → False

namespace Lock

/-- **The lock resource** of the mutex whose word is owned through `pt`, protecting `Rp`, with the
token `tok n` of the thread whose id has the code `n`: free, the word `0` in full beside `Rp`; or
held by thread `n`, half of the word at `ownerWord n` beside `n`'s token. -/
def res (pt : Perm → BitVec 32 → MProp Blk Loc Cell Info) (Rp : MProp Blk Loc Cell Info)
    (tok : Nat → MProp Blk Loc Cell Info) : MProp Blk Loc Cell Info := fun r =>
  (pt Perm.full 0 ∗ Rp) r ∨ ∃ n, n + 2 < 2 ^ 32 ∧ (pt Perm.half (ownerWord n) ∗ tok n) r

/-- What the holder `n` of the lock owns: its half of the word beside the protected resource. -/
abbrev held (pt : Perm → BitVec 32 → MProp Blk Loc Cell Info) (n : Nat)
    (Rp : MProp Blk Loc Cell Info) : MProp Blk Loc Cell Info :=
  pt Perm.half (ownerWord n) ∗ Rp

variable {pt : Perm → BitVec 32 → MProp Blk Loc Cell Info} {Rp : MProp Blk Loc Cell Info}
  {tok : Nat → MProp Blk Loc Cell Info}

theorem res_free : ∀ r, (pt Perm.full 0 ∗ Rp) r → res pt Rp tok r :=
  fun _ h => .inl h

theorem res_held {n : Nat} (hn : n + 2 < 2 ^ 32) :
    ∀ r, (pt Perm.half (ownerWord n) ∗ tok n) r → res pt Rp tok r :=
  fun _ h => .inr ⟨n, hn, h⟩

/-- What a thread `i` trying the lock may find, by case, beside its token `tok i` and the rest `F`
of what it owns, with the fact `G` on the state: free (`none`), or held by another thread `m`
(`some m`). -/
def pre {σ E : Type} (pt : Perm → BitVec 32 → MProp Blk Loc Cell Info)
    (Rp : MProp Blk Loc Cell Info) (tok : Nat → MProp Blk Loc Cell Info) (G : σ → Prop) (i : Nat)
    (F : MProp Blk Loc Cell Info) : Option Nat → SAssn Blk Loc Cell Info σ E
  | none => fun _ s _ r => G s ∧ (pt Perm.full 0 ∗ (Rp ∗ (tok i ∗ F))) r
  | some m => fun _ s _ r => (m + 2 < 2 ^ 32 ∧ m ≠ i) ∧
    (G s ∧ (pt Perm.half (ownerWord m) ∗ (tok m ∗ (tok i ∗ F))) r)

/-- **What a thread finds when it tries the lock**, owning its token: free, or held by another. -/
theorem find {σ E : Type} {G : σ → Prop} {i : Nat} {F : MProp Blk Loc Cell Info}
    (hexcl : ∀ r, (tok i ∗ tok i) r → False) {o : Orc} {s : σ} {h : List E}
    {r : Res Blk Loc Cell Info} (hr : G s ∧ (res pt Rp tok ∗ (tok i ∗ F)) r) :
    ∃ a, pre pt Rp tok G i F a o s h r := by
  obtain ⟨hg, a, b, hj, (hS | ⟨m, hm, hS⟩), hb⟩ := hr
  · have h' : ((pt Perm.full 0 ∗ Rp) ∗ (tok i ∗ F)) r := ⟨a, b, hj, hS, hb⟩
    exact ⟨none, hg, sep_ac (sep_assoc _ _ _) h'⟩
  · have h' : ((pt Perm.half (ownerWord m) ∗ tok m) ∗ (tok i ∗ F)) r := ⟨a, b, hj, hS, hb⟩
    rw [sep_assoc] at h'
    by_cases e : m = i
    · subst e
      exact (sep_elim_right h' fun _ h =>
        sep_elim_left (sep_ac (sep_assoc _ _ _).symm h) hexcl).elim
    · exact ⟨some m, ⟨hm, e⟩, hg, h'⟩

/-- **The lock as its holder `i` releases it**: held by `i`, so the two halves of the word make it
whole, beside `i`'s token, the protected resource and the rest `F` the holder owns. -/
theorem release (hw : WordLaws pt) {i : Nat} (hi : i + 2 < 2 ^ 32) {F : MProp Blk Loc Cell Info}
    {r : Res Blk Loc Cell Info} (h : (res pt Rp tok ∗ (held pt i Rp ∗ F)) r) :
    (pt Perm.full (ownerWord i) ∗ ((tok i ∗ Rp) ∗ F)) r := by
  rw [← sep_assoc] at h
  obtain ⟨c, f, hcf, ⟨a, b, hj, (hS | ⟨m, hm, hS⟩), hb⟩, hf⟩ := h
  · exact (hw.excl (show ((pt Perm.full 0 ∗ Rp) ∗ (pt Perm.half (ownerWord i) ∗ Rp)) c from
      ⟨a, b, hj, hS, hb⟩)).elim
  · have h' : ((pt Perm.half (ownerWord m) ∗ tok m) ∗
        (pt Perm.half (ownerWord i) ∗ Rp)) c := ⟨a, b, hj, hS, hb⟩
    obtain rfl := ownerWord_inj hm hi (hw.agree h')
    have h'' : (((pt Perm.half (ownerWord m) ∗ tok m) ∗
        (pt Perm.half (ownerWord m) ∗ Rp)) ∗ F) r := ⟨c, f, hcf, h', hf⟩
    rw [← hw.halves]
    exact sep_ac (by ac_rfl) h''

end Lock

end FVM.SyncObjects
