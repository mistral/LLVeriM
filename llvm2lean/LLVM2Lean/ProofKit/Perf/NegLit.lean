/-!
# Negative constants in a form the kernel checks cheaply

LLVM spells a negative constant as its two's complement: `add i64 %j, -1` reaches a proof as
`j + 18446744073709551615#64`. The elaborator handles that term, but the kernel may have to reduce
it: `BitVec.add` is `ofNat w (x.toNat + y.toNat)`, and `Nat.add` recurses on its second argument,
so with `x` a variable the kernel unfolds `x.toNat + (2⁶⁴ - 1)` one successor at a time, until
`(kernel) deep recursion detected` after minutes, or memory runs out. `x - 1#w` is the same value
(`BitVec.sub` is `ofNat w ((2ʷ - y.toNat) + x.toNat)`): the literal is now the first argument of
`Nat.add`, and the kernel stops at once on the variable.

What a prover gets (LLVM2Lean's simplification set already writes `-1` this way, `add_m1_8` …
`add_m1_64` in `LLVM2Lean/IR/Spec/Tactic.lean`):

* `add_neg_lit`: `x + n#w = x - k#w` when `n + k = 2ʷ`, for any other negative constant
  (`fun x => add_neg_lit x (n := 18446744073709551612) (k := 4) rfl` for `-4`), to hand to a
  verification-condition generator as a rewrite rule;
* `toNat_sub_one`: `(x - 1#w).toNat = x.toNat - 1` for `0 < x.toNat`, the arithmetic fact a loop
  counter's proof needs after the rewrite.

The proofs never ask `simp` or `omega` to reduce `x.toNat + (2ʷ - 1)`.
-/

namespace ProofKit.Perf

/-- **A negative constant as a subtraction**: `x + n#w = x - k#w` when `n + k = 2ʷ`, so `n#w` is
`-k`. -/
theorem add_neg_lit {w : Nat} (x : BitVec w) {n k : Nat} (h : n + k = 2 ^ w) :
    x + BitVec.ofNat w n = x - BitVec.ofNat w k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hP : 0 < 2 ^ w := Nat.two_pow_pos w
  have ha := Nat.mod_lt n hP
  have hb := Nat.mod_lt k hP
  have hab : (n % 2 ^ w + k % 2 ^ w) % 2 ^ w = 0 := by rw [← Nat.add_mod, h, Nat.mod_self]
  generalize n % 2 ^ w = a at ha hab ⊢
  generalize k % 2 ^ w = b at hb hab ⊢
  generalize 2 ^ w = P at hP ha hb hab ⊢
  by_cases hlt : a + b < P
  · rw [Nat.mod_eq_of_lt hlt] at hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [Nat.sub_zero, Nat.add_comm P, Nat.add_mod_right, Nat.add_zero]
  · have e : P - b = a := by
      have h2 : (a + b) % P = a + b - P := by
        rw [show a + b = (a + b - P) + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      omega
    rw [e, Nat.add_comm]

/-- **A counter's decrement**: `(x - 1#w).toNat = x.toNat - 1` when `x` is not `0`. -/
theorem toNat_sub_one {w : Nat} (x : BitVec w) (h : 0 < x.toNat) :
    (x - 1#w).toNat = x.toNat - 1 := by
  have hx := x.isLt
  have h1 : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, h1, show 2 ^ w - 1 + x.toNat = (x.toNat - 1) + 2 ^ w by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end ProofKit.Perf
