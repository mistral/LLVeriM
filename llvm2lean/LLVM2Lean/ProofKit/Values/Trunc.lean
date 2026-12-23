/-!
# Values: a rational `±n/d` truncated toward zero, and its integer range

What a prover gets: `truncQ`, the truncation toward zero of a rational given as a sign and a
fraction (the shape `(negative, n, d)` a float's value takes as a rational), and `FitsTrunc`, the
condition "the truncation fits a `w`-bit integer" restated on `n` and `d` with no division, so that
it is decided on literals (`decide`) and needs no `n / d` reasoning (`omega` relates neither
`n / d` with its cast nor powers). `truncQ_fits_iff` links the two forms.

Used for conversions from a floating-point value to an integer (`fptosi`, `fptoui`), whose result
is the truncation of the operand's value when it fits.
-/

namespace ProofKit.Values

/-- `±n/d` truncated toward zero: `-(n / d)` when the sign is negative, `n / d` otherwise. -/
def truncQ : Bool × Nat × Nat → Int
  | (ng, n, d) => if ng then -((n / d : Nat) : Int) else ((n / d : Nat) : Int)

/-- **The truncation of `±n/d` fits a `w`-bit integer**, signed (`[-2^(w-1), 2^(w-1))`) or
unsigned (`[0, 2^w)`), stated on `n` and `d` without division: signed, `n < (2^(w-1) + 1) * d`
when negative and `n < 2^(w-1) * d` otherwise; unsigned, `n < d` when negative (the truncation is
`0`) and `n < 2^w * d` otherwise. -/
abbrev FitsTrunc (signed : Bool) (w : Nat) : Bool × Nat × Nat → Prop
  | (ng, n, d) =>
    if signed then (if ng then n < (2 ^ (w - 1) + 1) * d else n < 2 ^ (w - 1) * d)
    else (if ng then n < d else n < 2 ^ w * d)

/-- The integer range of a `w`-bit integer, signed or unsigned, on `truncQ`'s value. -/
abbrev InIntRange (signed : Bool) (w : Nat) (z : Int) : Prop :=
  if signed then -((2 : Int) ^ (w - 1)) ≤ z ∧ z < (2 : Int) ^ (w - 1) else 0 ≤ z ∧ z < (2 : Int) ^ w

/-- **`truncQ` in range iff `FitsTrunc`**, for a positive denominator. -/
theorem truncQ_fits_iff (signed : Bool) (w : Nat) {ng : Bool} {n d : Nat} (hd : 0 < d) :
    InIntRange signed w (truncQ (ng, n, d)) ↔ FitsTrunc signed w (ng, n, d) := by
  have e : ∀ m, n < m * d ↔ n / d < m := fun m => (Nat.div_lt_iff_lt_mul hd).symm
  have e0 : n < d ↔ n / d < 1 := by rw [← e 1, Nat.one_mul]
  have hk : ∀ k : Nat, ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := fun k => by push_cast; rfl
  have hK := Nat.two_pow_pos (w - 1)
  have hK' := Nat.two_pow_pos w
  simp only [InIntRange, FitsTrunc, truncQ]
  rw [e, e, e, e0, hk, hk]
  generalize n / d = q
  generalize 2 ^ (w - 1) = K at hK ⊢
  generalize 2 ^ w = K' at hK' ⊢
  cases signed <;> cases ng <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end ProofKit.Values
