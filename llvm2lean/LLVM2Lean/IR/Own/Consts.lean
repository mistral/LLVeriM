import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallBody

/-!
# Integer constants that are not values, and a returned integer under a `range`, for the walk

**`undef` and `poison` at an integer type** (`Spec.const_undef_int`, `Spec.const_poison_int`): both
evaluate to the poison integer, deterministically, reading and keeping the state. The semantics
reads `undef` as poison (docs: readings of LangRef, "undef read as poison"), a named deviation that
adds UB to LangRef's `undef`: an `undef` may be any value at each use, a poison value makes every
use that LangRef calls UB on some value UB. The lift keeps that reading: the walk's step is the
whole-state specification's answer, so a constant `undef` that reaches a branch, an address or a
`noundef` boundary is UB in a native proof as it is in a whole-state one. Clang emits it for a `phi`
input that no path reads, such as a loop's return value before its first iteration.

**A returned integer under a `range`**: the `ret` checks the function's return attributes on the
value (`termB`); `Spec.checkAttrs_int` leaves a record that is not `plain` to `checkAttrsFull`, whose
lift `triple_checkAttrsFull_int` (`IR/Own/CallBody.lean`, imported here) keys on any integer, so the
walk passes a `ret` under `range(iN lo, hi)` with one side condition, that a defined value is in the
range (`Option.all (inRange x ·.1 ·.2) (some (lo, hi))`), and a frame pop after it as any other
`ret` (`lspec_popFrame`, `ltripleL_popFrame_kept`). A value outside the range would be poison
(`LangRef c46feed:1947`); the walk does not take that branch, so a proof shows the value in the
range. `inRange_iff` states the test of LangRef's half-open, wrapping range `[lo, hi)`
(`LangRef c46feed:1951-1953`): the value's distance from `lo`, modulo `2ᴺ`, below the range's
length, which covers a wrapping range such as Clang's `range(i32 -1, -2147483648)` (parsed as
`[2³² - 1, 2³¹)`). Equal bounds hold every value: that is the semantics' convention
(`IR.Sem.inRange`), not LangRef's, which makes `0, 0` the empty range and forbids other equal
pairs (`LangRef c46feed:1954-1955`); the elaborator maps `0, 0` to `ParamAttrs.rangeEmpty` and
rejects the others, so no equal pair of a `range` attribute reaches the test.
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

attribute [lspec_pres] Spec.const_undef_int Spec.const_poison_int

/-- The distance from `b` to `a` modulo `2ʷ`. -/
private theorem toNat_sub_eq_ite {w : Nat} (a b : BitVec w) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ w - b.toNat + a.toNat := by
  rw [BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  split
  · rw [show 2 ^ w - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- **A `range(iN lo, hi)` attribute's test** (`inRange`): a value is in LangRef's half-open,
wrapping range `[lo, hi)` when its distance from `lo`, modulo `2ᴺ`, is below the range's length,
`hi - lo` modulo `2ᴺ`. Equal bounds hold every value, the semantics' convention (`IR.Sem.inRange`);
LangRef makes `0, 0` the empty range (`ParamAttrs.rangeEmpty`) and forbids other equal pairs. -/
theorem inRange_iff {w : Nat} (x : BitVec w) (lo hi : Int) :
    inRange x lo hi = true ↔ BitVec.ofInt w lo = BitVec.ofInt w hi ∨
      (x - BitVec.ofInt w lo).toNat < (BitVec.ofInt w hi - BitVec.ofInt w lo).toNat := by
  simp only [inRange]
  generalize BitVec.ofInt w lo = l
  generalize BitVec.ofInt w hi = h
  have hl := l.isLt
  have hh := h.isLt
  have hx := x.isLt
  rw [toNat_sub_eq_ite, toNat_sub_eq_ite]
  have e : l = h ↔ l.toNat = h.toNat := ⟨congrArg _, BitVec.eq_of_toNat_eq⟩
  rw [e]
  by_cases h1 : l.toNat < h.toNat <;> by_cases h2 : h.toNat < l.toNat <;>
    by_cases h3 : l.toNat ≤ x.toNat <;> by_cases h4 : l.toNat ≤ h.toNat <;>
    simp [h1, h2, h3, h4] <;> first | omega | (exfalso; omega)

end LLVM2Lean.IR.Own
