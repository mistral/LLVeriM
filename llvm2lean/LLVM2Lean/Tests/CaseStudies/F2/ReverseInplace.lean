import LLVM2Lean.Tests.CaseStudies.F2.ReverseInplaceIR

/-!
# F2 `reverse_inplace`: in-place reversal of an `int` array (functional, `-O1`)

```c
__attribute__((noinline)) void reverse(int *a, unsigned n) {
  if (n == 0) return;
  unsigned i = 0, j = n - 1;
  while (i < j) { int t = a[i]; a[i] = a[j]; a[j] = t; i++; j--; }
}
```

`bench/cases/f2/ll/reverse_inplace.O1.ll`, card `bench/cases/f2/reverse_inplace.yaml`, target
`rev_spec`. The module `revMod` and the array after `i` swaps (`rv`) are in
`LLVM2Lean/Tests/CaseStudies/F2/ReverseInplaceIR.lean`. This module holds the swap algebra (`rv_step`, `rv_done`).
`rev_spec` is proved in `LLVM2Lean/Tests/CaseStudies/Ported/F2/ReverseInplace.lean`, from its contract over owned
memory (`rev_rel`) in the same file.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F2.ReverseInplace

section
variable {w : Who}

@[simp] theorem length_rv (xs : List (BitVec 32)) (i : Nat) : (rv xs i).length = xs.length := by
  simp [rv]

theorem rv_get' (xs : List (BitVec 32)) (i k : Nat) (hk : k < xs.length) :
    (rv xs i)[k]'(by simpa using hk) =
      if k < i ∨ xs.length ≤ k + i then xs[xs.length - 1 - k] else xs[k] := by
  simp only [rv, List.getElem_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]
  split
  · have hk' : xs.length - 1 - k < xs.length := by omega
    simp [List.getElem?_eq_getElem hk']
  · simp

/-- An element not swapped yet. -/
theorem rv_get (xs : List (BitVec 32)) (i k : Nat) (hk : k < xs.length) (h1 : i ≤ k)
    (h2 : k + i < xs.length) : (rv xs i)[k]'(by simpa using hk) = xs[k] := by
  rw [rv_get' _ _ _ hk, ite_eq_right_iff.mpr (by omega)]

theorem rv_zero (xs : List (BitVec 32)) : rv xs 0 = xs := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv] at h1
  exact rv_get xs 0 k h1 (by omega) (by omega)

/-- One swap of `i` and `j = |xs| - 1 - i`. -/
theorem rv_step (xs : List (BitVec 32)) (i j : Nat) (hij : i < j) (hL : j + i + 1 = xs.length) :
    ((rv xs i).set i xs[j]).set j xs[i] = rv xs (i + 1) := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv, List.length_set] at h1
  simp only [List.getElem_set, rv_get' _ _ _ h1]
  by_cases hkj : j = k
  · subst hkj; simp; first | (congr 1; omega) | (split <;> first | omega | (congr 1; omega))
  · by_cases hki : i = k
    · subst hki; simp [hkj]; first | (congr 1; omega) | (split <;> first | omega | (congr 1; omega))
    · simp only [hkj, hki, ite_false]; split <;> split <;> first | rfl | omega

/-- When `i` meets `j`, the array is reversed. -/
theorem rv_done (xs : List (BitVec 32)) (i j : Nat) (hij : j ≤ i) (hL : j + i + 1 = xs.length) :
    rv xs i = xs.reverse := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv] at h1
  simp only [rv_get' _ _ _ h1, List.getElem_reverse]
  split
  · rfl
  · congr 1; omega

theorem reverse_short (xs : List (BitVec 32)) (h : xs.length ≤ 1) : xs.reverse = xs := by
  match xs, h with
  | [], _ => rfl
  | [_], _ => rfl

end

end CaseStudies.F2.ReverseInplace
