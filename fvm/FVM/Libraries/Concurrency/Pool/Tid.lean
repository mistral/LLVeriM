/-!
# Thread ids: a thread's place in the spawn tree

A thread's id is its parent's id extended by the index of its creation among the parent's creations,
threads and barriers numbered together (`Thr.next`, `Pool.Basic`): the start's thread is `root`, and
the `k`-th thread or barrier that thread `t` creates (counting from `0`) is `t.child k` (docs: pool,
"Thread ids"). As a value, an id is the list of these indices from the thread up to the root,
the thread's own index first, so the parent of `k :: t` is `t` and a thread's descendants are the
ids that end with its own (`IsSuffix`).

**Why not the creation order.** An id given in creation order (the number of threads created before)
depends on the interleaving: two threads that each spawn a child number their children in the order
the two spawns ran. A tree id depends only on the parent's id and on how many threads and barriers
the parent created before, which the events it emitted say: a re-interleaving that keeps each
thread's
events keeps every thread's id (`Reach.spawns`, `Pool.Run`), and with it what the thread's steps
receive (`Prog.step`) and the oracle it reads (`POrc.thr`).

**The encoding** `enc` is an injective map of ids to `Nat` (`dec_enc`), `0` for the root: an
instance whose thread ids are numbers reads them through it. It is Cantor's pairing of the index
with the parent's code, plus one, so the `k`-th child of the root has the code `k(k+1)/2 + 1`: a
wide tree has small codes, and each level of depth squares them, so a deep chain of spawns
outgrows a fixed-width integer early (an instance with fixed-width ids answers `unsupported` past
it).

**Credits.** The pairing numbers the pairs along diagonals, as G. Cantor, "Ein Beitrag zur
Mannigfaltigkeitslehre", J. reine angew. Math. 84, 1878, §8, numbers the pairs of positive
integers; the code of `t.child k` is Cantor's number of the pair `(enc t + 1, k + 1)` (docs:
credits, "The pool").
-/

namespace FVM.Concurrency

/-- **A thread id**: the indices of the creations that lead from the root to the thread, the
thread's own index first (`Tid.child`). A barrier's id is built the same way. -/
abbrev Tid := List Nat

namespace Tid

/-- The id of the start's thread. -/
def root : Tid := []

/-- The id of the `k`-th thread or barrier (counting from `0`) that thread `t` creates. -/
def child (t : Tid) (k : Nat) : Tid := k :: t

theorem child_ne_root (t : Tid) (k : Nat) : t.child k ≠ root := List.cons_ne_nil _ _

theorem child_inj {t t' : Tid} {k k' : Nat} : t.child k = t'.child k' ↔ t = t' ∧ k = k' := by
  simp [child, and_comm]

@[simp] theorem length_child (t : Tid) (k : Nat) : (t.child k).length = t.length + 1 := rfl

theorem child_ne_self (t : Tid) (k : Nat) : t.child k ≠ t := fun h => by
  have := congrArg List.length h; simp at this

/-- A thread is neither its child nor one of the child's descendants: their ids are longer than
the thread's. -/
theorem not_child_suffix_self (t : Tid) (k : Nat) : ¬ t.child k <:+ t := fun h => by
  have := h.length_le; simp at this; omega

/-! ## The encoding -/

/-- The `s`-th triangular number, `s(s+1)/2`. -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + s + 1

/-- **Cantor's pairing**: the pairs on the diagonals `a + b = s` numbered in order of `s`, then of
`b`. -/
def pair (a b : Nat) : Nat := tri (a + b) + b

/-- The diagonal of `n`: from `s`, the first `s'` with `n < tri (s' + 1)`, searched for at most
`f` steps. -/
def diag (n : Nat) : Nat → Nat → Nat
  | s, 0 => s
  | s, f + 1 => if n < tri (s + 1) then s else diag n (s + 1) f

/-- The inverse of `pair` (`unpair_pair`). -/
def unpair (n : Nat) : Nat × Nat :=
  let s := diag n 0 (n + 1)
  (s - (n - tri s), n - tri s)

/-- **The code of an id**: `0` for the root, one more than the pairing of the index with the
parent's code otherwise. -/
def enc : Tid → Nat
  | [] => 0
  | k :: t => pair k (enc t) + 1

/-- The id of a code, read with at most `f` levels. -/
def decAux : Nat → Nat → Tid
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => (unpair n).1 :: decAux f (unpair n).2

/-- **The id of a code** (`dec_enc`): a code has at most as many levels as its value. -/
def dec (n : Nat) : Tid := decAux (n + 1) n

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero => cases Nat.le_zero.mp h; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have := ih (Nat.le_of_lt_succ h); simp only [tri]; omega
    · exact Nat.le_refl _

theorem le_tri (s : Nat) : s ≤ tri s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih => simp only [tri]; omega

theorem diag_eq {n S : Nat} (h₁ : tri S ≤ n) (h₂ : n < tri (S + 1)) :
    ∀ f s, s ≤ S → S - s < f → diag n s f = S := by
  intro f
  induction f with
  | zero => intro s _ h; omega
  | succ f ih =>
    intro s hs hf
    simp only [diag]
    rcases Nat.lt_or_eq_of_le hs with hs | rfl
    · have : tri (s + 1) ≤ tri S := tri_mono hs
      have hn : ¬ n < tri (s + 1) := by omega
      simp only [hn, ↓reduceIte]
      exact ih (s + 1) hs (by omega)
    · simp only [h₂, ↓reduceIte]

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  have h₂ : pair a b < tri (a + b + 1) := by simp only [pair, tri]; omega
  have hd : diag (pair a b) 0 (pair a b + 1) = a + b :=
    diag_eq (by simp only [pair]; omega) h₂ _ _ (Nat.zero_le _)
      (by have := le_tri (a + b); simp only [pair]; omega)
  rw [unpair]; rw [hd]
  simp only [pair, Prod.mk.injEq]; omega

theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  have := le_tri (a + b); simp only [pair]; omega

theorem decAux_enc : ∀ (t : Tid) (f : Nat), enc t < f → decAux f (enc t) = t
  | [], f, h => by cases f with
    | zero => cases h
    | succ f => rfl
  | k :: t, f, h => by
    cases f with
    | zero => cases h
    | succ f =>
      simp only [enc] at h ⊢
      simp only [decAux, unpair_pair]
      rw [decAux_enc t f (Nat.lt_of_le_of_lt (le_pair_right k (enc t)) (by omega))]

/-- **Decoding inverts the encoding.** -/
@[simp] theorem dec_enc (t : Tid) : dec (enc t) = t := decAux_enc t _ (Nat.lt_succ_self _)

/-- **The encoding is injective.** -/
theorem enc_inj {t t' : Tid} (h : enc t = enc t') : t = t' := by
  rw [← dec_enc t, h, dec_enc]

@[simp] theorem enc_root : enc root = 0 := rfl

theorem enc_eq_zero {t : Tid} : enc t = 0 ↔ t = root := by
  cases t with
  | nil => simp [root, enc]
  | cons k t => simp [root, enc]

end Tid

end FVM.Concurrency
