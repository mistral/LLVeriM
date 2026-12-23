import LLVM2Lean.ProofKit.Perf.NegLit

/-! Tests of `LLVM2Lean.ProofKit.Perf.NegLit`: the lemmas match the literal forms a VC carries, and the
kernel checks their uses at once. -/

open ProofKit.Perf

/-- `-1` at 64 bits, through the general lemma. -/
example (j : BitVec 64) : j + 18446744073709551615#64 = j - 1#64 := add_neg_lit j rfl

/-- `-4` at 64 bits, through the general lemma. -/
example (p : BitVec 64) : p + 18446744073709551612#64 = p - 4#64 := add_neg_lit p rfl

/-- `0` is `-0`: the degenerate case of `add_neg_lit`. -/
example (p : BitVec 8) : p + 0#8 = p - BitVec.ofNat 8 256 := add_neg_lit p rfl

/-- A loop counter's decrement and its bound, at 64 bits, as a proof uses them. -/
example (j i : BitVec 64) (h : i.toNat < j.toNat) : (j - 1#64).toNat + 1 = j.toNat := by
  rw [toNat_sub_one j (by omega)]; omega

/-- The rewrite as a `simp` rule on a term with the literal inside. -/
example (j : BitVec 64) (h : 0 < j.toNat) :
    ((j + 18446744073709551615#64) &&& 4294967295#64).toNat ≤ j.toNat - 1 := by
  have m1 : ∀ x : BitVec 64, x + 18446744073709551615#64 = x - 1#64 := fun x => add_neg_lit x rfl
  simp only [m1, BitVec.toNat_and]
  rw [toNat_sub_one j h]
  exact Nat.and_le_left
