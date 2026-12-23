import LLVM2Lean.IR.Concurrency.Bind.Req

/-!
# Choices decoded from an oracle answer

A redrawable pick draws every choice from every log at some answer of the oracle (`Pick.Redraw`,
`IR/Concurrency/Bind/Guess.lean`), the property the relabelled bridge's draws are derived from
(`tprogG_redrawOn`, `IR/Concurrency/Bind/RedrawSem.lean`). The guessing heap's choices are
data (bytes, coherence keys, lists of them), so each is the decoding of some natural number:
`Drawn α` gives a decoder `draw` with a code per value (`code`) that it decodes back (`draw_code`).

The pairing of the naturals is `pair a b = 2 ^ a * (2 * b + 1) - 1`, decoded by halving
(`unpair`); a list is coded by nesting pairs, a sum type by a tag in the first component. Decoding
an answer costs a halving per bit; a code puts its first component in an exponent, so the codes of
nested data grow as towers: they serve the proofs (`draw_code`), not the runs.
-/

namespace LLVM2Lean.IR
open FVM

/-- **A type every value of which an oracle answer decodes to**: the decoder `draw`, and a code per
value (`code`) that it decodes back (`draw_code`). -/
class Drawn (α : Type) where
  /-- The value an answer decodes to. -/
  draw : Nat → α
  /-- An answer that decodes to the value. -/
  code : α → Nat
  /-- **Every value is drawn**: its code decodes to it. -/
  draw_code : ∀ a, draw (code a) = a

namespace Drawn

/-- The pairing's decoder from `m = 2 ^ a * (2 * b + 1)`: halve while even, counting from `k`. -/
def unpairGo (m k : Nat) : Nat × Nat :=
  if _h : m ≠ 0 ∧ m % 2 = 0 then unpairGo (m / 2) (k + 1) else (k, (m - 1) / 2)
termination_by m
decreasing_by omega

/-- **A pairing of the naturals**: `2 ^ a * (2 * b + 1) - 1`. -/
def pair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1) - 1

/-- The pairing's decoder. -/
def unpair (n : Nat) : Nat × Nat := unpairGo (n + 1) 0

theorem unpairGo_eq (a b k : Nat) : unpairGo (2 ^ a * (2 * b + 1)) k = (k + a, b) := by
  induction a generalizing k with
  | zero =>
    rw [unpairGo, dite_eq_right (by simp only [Nat.pow_zero, Nat.one_mul]; omega)]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    congr 1; omega
  | succ a ih =>
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    have he : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hc : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos hp (by omega)
    rw [he, unpairGo, dite_eq_left (by omega),
      show 2 * (2 ^ a * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) by omega, ih]
    congr 1; omega

theorem pair_add_one (a b : Nat) : pair a b + 1 = 2 ^ a * (2 * b + 1) := by
  have hc : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  unfold pair; omega

/-- The pairing decodes back. -/
@[simp] theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair; rw [pair_add_one, unpairGo_eq, Nat.zero_add]

/-- The second component is at most the pair. -/
theorem le_pair (a b : Nat) : b ≤ pair a b := by
  have h := Nat.le_mul_of_pos_left (2 * b + 1) (Nat.two_pow_pos a)
  have := pair_add_one a b
  omega

instance : Drawn Nat := ⟨id, id, fun _ => rfl⟩

instance : Drawn Unit := ⟨fun _ => (), fun _ => 0, fun _ => rfl⟩

instance : Drawn Bool where
  draw n := n % 2 == 1
  code b := if b then 1 else 0
  draw_code b := by cases b <;> rfl

instance (w : Nat) : Drawn (BitVec w) where
  draw n := BitVec.ofNat w n
  code v := v.toNat
  draw_code v := by simp

instance : Drawn (Fin 8) where
  draw n := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  code i := i.val
  draw_code i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

instance : Drawn Int where
  draw n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  code i := match i with
    | .ofNat k => 2 * k
    | .negSucc k => 2 * k + 1
  draw_code i := by
    cases i with
    | ofNat k =>
      show (if 2 * k % 2 = 0 then Int.ofNat (2 * k / 2) else Int.negSucc (2 * k / 2)) = .ofNat k
      rw [ite_eq_left (by omega)]; congr 1; omega
    | negSucc k =>
      show (if (2 * k + 1) % 2 = 0 then Int.ofNat ((2 * k + 1) / 2)
        else Int.negSucc ((2 * k + 1) / 2)) = .negSucc k
      rw [ite_eq_right (by omega)]; congr 1; omega

instance {α β : Type} [Drawn α] [Drawn β] : Drawn (α × β) where
  draw n := (draw (unpair n).1, draw (unpair n).2)
  code p := pair (code p.1) (code p.2)
  draw_code p := by simp [draw_code]

instance {α : Type} [Drawn α] : Drawn (Option α) where
  draw n := match n with
    | 0 => none
    | n + 1 => some (draw n)
  code o := match o with
    | none => 0
    | some a => code a + 1
  draw_code o := by cases o <;> simp [draw_code]

/-- A list decoded from `n` with fuel `f`: empty at `0`, else a head and a tail from the pair. -/
def drawList {α : Type} [Drawn α] : Nat → Nat → List α
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => draw (unpair n).1 :: drawList f (unpair n).2

/-- A list's code: `0` for the empty list, else one more than the pair of the head's and the
tail's. -/
def codeList {α : Type} [Drawn α] : List α → Nat
  | [] => 0
  | a :: l => pair (code a) (codeList l) + 1

theorem drawList_codeList {α : Type} [Drawn α] (l : List α) :
    ∀ f, codeList l ≤ f → drawList f (codeList l) = l := by
  induction l with
  | nil => intro f _; cases f <;> rfl
  | cons a l ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [codeList] at hf; omega⟩
    simp only [codeList, drawList, unpair_pair, draw_code, List.cons.injEq, true_and]
    exact ih f (by have := le_pair (code a) (codeList l); simp only [codeList] at hf; omega)

instance {α : Type} [Drawn α] : Drawn (List α) where
  draw n := drawList n n
  code := codeList
  draw_code l := drawList_codeList l _ (Nat.le_refl _)

/-- A value of a sum type with up to three cases, by its tag (`0`, `1`, `2`) and its fields'
code. -/
def tagged (t c : Nat) : Nat := pair t c

instance : Drawn Keep where
  draw n := match n % 3 with
    | 0 => .none
    | 1 => .read
    | _ => .all
  code k := match k with
    | .none => 0
    | .read => 1
    | .all => 2
  draw_code k := by cases k <;> rfl

instance : Drawn Root where
  draw n :=
    let (t, c) := unpair n
    match t with
    | 0 => .arg (draw (unpair c).1) (draw (unpair (unpair c).2).1) (draw (unpair (unpair c).2).2)
    | 1 => .inr (draw (unpair c).1) (draw (unpair c).2)
    | 3 => .mask (draw (unpair c).1) (draw (unpair c).2)
    | _ => .env
  code r := match r with
    | .arg act i keep => tagged 0 (pair (code act) (pair (code i) (code keep)))
    | .inr lo hi => tagged 1 (pair (code lo) (code hi))
    | .env => tagged 2 0
    | .mask o g => tagged 3 (pair (code o) (code g))
  draw_code r := by cases r <;> simp [tagged, draw_code]

instance : Drawn Ptr where
  draw n := ⟨draw (unpair n).1, draw (unpair (unpair n).2).1, draw (unpair (unpair n).2).2⟩
  code p := pair (code p.blk) (pair (code p.off) (code p.tags))
  draw_code p := by cases p; simp [draw_code]

instance : Drawn Byte where
  draw n :=
    let (t, c) := unpair n
    match t with
    | 0 => .bits (draw (unpair c).1) (draw (unpair c).2)
    | 1 => .frag (draw (unpair c).1) (draw (unpair (unpair c).2).1) (draw (unpair (unpair c).2).2)
    | _ => .unspec
  code b := match b with
    | .bits v pm => tagged 0 (pair (code v) (code pm))
    | .frag p i as => tagged 1 (pair (code p) (pair (code i) (code as)))
    | .unspec => tagged 2 0
  draw_code b := by cases b <;> simp [tagged, draw_code]

/-- **A request's choices are drawn**: each choice type of the byte binding at LLVM's bytes. -/
@[instance_reducible] def chDrawn : {β : Type} → (q : BReq β) → Drawn q.Ch
  | _, .read .. => inferInstanceAs (Drawn (List BCh))
  | _, .write .. => inferInstanceAs (Drawn (List Nat))
  | _, .upd .. => inferInstanceAs (Drawn (List BCh × List Nat))
  | _, .fence .. => inferInstanceAs (Drawn Unit)

end Drawn

end LLVM2Lean.IR
