import LLVM2Lean.Tests.CaseStudies.F1.MidpointIR
import LLVM2Lean.Tests.CaseStudies.Ported.F1.Midpoint

/-!
# F1 `midpoint`: `mid` computes `floor((a + b) / 2)` for every pair of `int`s (`-O2`)

```c
__attribute__((noinline)) int mid(int a, int b) { return (a & b) + ((a ^ b) >> 1); }
```

`bench/cases/f1/ll/midpoint.O2.ll`, card `bench/cases/f1/midpoint.yaml`, target `mid_spec`. `mid`
(`f0`) is one block: `and`, `xor`, `ashr 1`, `add nsw`. The `add nsw` never overflows:
`(a & b) + ((a ^ b) >> 1)` is `floor((a + b) / 2)`, which lies between `a` and `b`. The module
`midMod` and the definitions of the statements are in `LLVM2Lean/Tests/CaseStudies/F1/MidpointIR.lean`; `mid_spec`
is proved in `LLVM2Lean/Tests/CaseStudies/Ported/F1/Midpoint.lean`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B2 BenchProofs.B1

namespace CaseStudies.F1.Midpoint

section
variable {w : Who}

/-- **`midBV` is `floor((a + b) / 2)`** on the signed values (`Int./` by `2` rounds down). -/
theorem midBV_toInt (a b : BitVec 32) : (midBV a b).toInt = (a.toInt + b.toInt) / 2 := by
  have ha := a.toInt_lt; have ha' := a.le_toInt; have hb := b.toInt_lt; have hb' := b.le_toInt
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha ha' hb hb'
  unfold midBV
  rw [BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by omega), BitVec.toInt_sshiftRight,
    BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), Int.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]
  rw [Int.bmod_eq_of_le_mul_two (x := a.toInt + b.toInt) (by omega) (by omega),
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  rfl

/-- **`mid_spec`: `mid` computes `floor((a + b) / 2)`, total correctness at `-O2`.** In any module
whose function `g` is this `mid`, from any caller state where `mid` is not active and whose
memory is well formed (`Mem.Wf`), the call of `mid(a, b)`, for every pair of `int`s, returns
`midBV a b` (`midBV_toInt`: `floor((a + b) / 2)`), keeps the caller's state (`St.Kept`), and has no
UB (the `add nsw` is never poison), no `unsupported` outcome and no divergence (`ET`). -/
theorem mid_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some midMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ :=
  ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.F1.Midpoint.mid_spec mdl g hg a b tys s₀).le_wp
    o s hi ⟨hs, hg', hs ▸ hw⟩⟩

/-- **Witness**: `mid_spec`'s hypotheses hold for `midMod`'s own `mid` from the empty
state. -/
theorem mid_pre_empty : stEmpty = stEmpty ∧ 0 ∉ stEmpty.active ∧
    midMod.funcs[0]? = some midMod.f0 ∧ stEmpty.mem.Wf :=
  ⟨rfl, by simp [stEmpty], rfl, Mem.Wf.empty⟩

/-- The values of `main`'s calls: `mid(INT_MAX, INT_MAX - 2) = INT_MAX - 1`, `mid(-7, 2) = -3`,
`mid(INT_MIN, INT_MIN) = INT_MIN`, `mid(10, 20) = 15`. -/
example : midBV (BitVec.intMax 32) (BitVec.intMax 32 - 2) = BitVec.intMax 32 - 1 ∧
    midBV (-7) 2 = -3 ∧ midBV (BitVec.intMin 32) (BitVec.intMin 32) = BitVec.intMin 32 ∧
    midBV 10 20 = 15 := by decide

end

end CaseStudies.F1.Midpoint
