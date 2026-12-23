/-!
# Values: the overflow flags of `BitVec` against the exact integer result

What a prover gets: each of the six overflow flags of `BitVec`'s addition, subtraction and
multiplication (`saddOverflow`, `uaddOverflow`, `ssubOverflow`, `usubOverflow`, `smulOverflow`,
`umulOverflow`) stated as "the exact result is out
of range", and, when the flag is clear, the wrapped result's value equal to the exact one. The
flags are what checked-arithmetic code computes (C's `__builtin_*_overflow`); these lemmas turn a
specification over `Int`/`Nat` (`a * b` fits in `int`) into the flag and back.

* `<op>Overflow_eq_false_iff`: the flag is clear iff the exact result is in range
  (`[-2^(w-1), 2^(w-1))` signed, `[0, 2^w)` unsigned).
* No overflow, the wrapped result's value is the exact one: Lean core's
  `BitVec.toInt_<op>_of_not_<op>Overflow` and `BitVec.toNat_<op>_of_not_<op>Overflow` (signed
  `sadd`/`ssub`/`smul`, unsigned `uadd`/`usub`/`umul`). From a cleared flag `h : … = false`, pass
  `Bool.ne_true_of_eq_false h`.
* A negated counter (`sub nsw i64 0, %k`, as in `end[-k]`): `ssubOverflow_zero_left` (`@[simp]`, the
  flag is `k = intMin w`), `ssubOverflow_zero_left_eq_false` (clear when `k ≠ intMin w`; a proof
  rewrites with it so that the index reaches `getelementptr` defined) and
  `toInt_zero_sub_of_ne_intMin` (its value, `-k`).
-/

namespace ProofKit.Values

variable {w : Nat} (x y : BitVec w)

/-! ## The flags as range conditions -/

theorem saddOverflow_eq_false_iff : x.saddOverflow y = false ↔
    -(2 : Int) ^ (w - 1) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ (w - 1) := by
  simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem ssubOverflow_eq_false_iff : x.ssubOverflow y = false ↔
    -(2 : Int) ^ (w - 1) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ (w - 1) := by
  simp only [BitVec.ssubOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem smulOverflow_eq_false_iff : x.smulOverflow y = false ↔
    -(2 : Int) ^ (w - 1) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ (w - 1) := by
  simp only [BitVec.smulOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem uaddOverflow_eq_false_iff : x.uaddOverflow y = false ↔ x.toNat + y.toNat < 2 ^ w := by
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]; omega

theorem usubOverflow_eq_false_iff : x.usubOverflow y = false ↔ y.toNat ≤ x.toNat := by
  simp only [BitVec.usubOverflow, decide_eq_false_iff_not]; omega

theorem umulOverflow_eq_false_iff : x.umulOverflow y = false ↔ x.toNat * y.toNat < 2 ^ w := by
  simp only [BitVec.umulOverflow, decide_eq_false_iff_not]; omega

/-! ## A negated counter: `0 - k` -/

/-- `0 - k` keeps its signed value unless `k` is `intMin`. -/
theorem ssubOverflow_zero_left_eq_false_iff (hw : 0 < w) (k : BitVec w) :
    (0#w).ssubOverflow k = false ↔ k ≠ BitVec.intMin w := by
  rw [ssubOverflow_eq_false_iff, BitVec.toInt_zero, Int.zero_sub]
  have h1 := BitVec.toInt_intMin_of_pos hw
  have hlt := k.toInt_lt
  have hle := k.le_toInt
  constructor
  · rintro ⟨-, h3⟩ rfl
    rw [h1] at h3
    omega
  · intro hk
    have : k.toInt ≠ -2 ^ (w - 1) := fun h => hk (BitVec.eq_of_toInt_eq (h.trans h1.symm))
    omega

/-- **The signed overflow flag of `0 - k`** (`sub nsw 0, %k`) is `k = intMin w`. -/
@[simp] theorem ssubOverflow_zero_left (hw : 0 < w) (k : BitVec w) :
    (0#w).ssubOverflow k = decide (k = BitVec.intMin w) := by
  rcases h : (0#w).ssubOverflow k
  · exact (decide_eq_false ((ssubOverflow_zero_left_eq_false_iff hw k).1 h)).symm
  · refine (decide_eq_true (Decidable.not_not.1 fun hk => ?_)).symm
    rw [(ssubOverflow_zero_left_eq_false_iff hw k).2 hk] at h
    cases h

/-- **A negated counter does not overflow** when `k ≠ intMin w`: a proof rewrites with it, so
that `sub nsw 0, %k` is defined. -/
theorem ssubOverflow_zero_left_eq_false {k : BitVec w} (hk : k ≠ BitVec.intMin w) :
    (0#w).ssubOverflow k = false := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact (hk (BitVec.of_length_zero.trans BitVec.of_length_zero.symm)).elim
  · exact (ssubOverflow_zero_left_eq_false_iff hw k).2 hk

/-- **The value of a negated counter**: `0 - k` is `-k` on the signed values, for `k ≠ intMin w`. -/
theorem toInt_zero_sub_of_ne_intMin {k : BitVec w} (hk : k ≠ BitVec.intMin w) :
    (0#w - k).toInt = -k.toInt := by
  rw [BitVec.zero_sub, BitVec.toInt_neg_of_ne_intMin hk]

end ProofKit.Values
