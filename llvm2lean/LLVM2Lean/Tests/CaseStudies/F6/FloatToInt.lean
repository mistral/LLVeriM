import LLVM2Lean.Tests.CaseStudies.F6.FloatToIntIR
import LLVM2Lean.Tests.CaseStudies.Ported.F6.FloatToInt

/-!
# F6 `float_to_int`: `fptosi` at the edges of `int` (target `to_i32_spec`, `-O1`)

```c
__attribute__((noinline)) int to_i32(double x) { return (int)x; }
```

`bench/cases/f6/ll/float_to_int.O1.ll`, card `bench/cases/f6/float_to_int.yaml`. Functions: 0
`@to_i32`, 1 `@to_u32`, 2 `@to_i8`, 3 `@main`. `to_i32` is one block, `fptosi double %x to i32`
then `ret`. Its return carries no `noundef` (C returns), so an out-of-range operand returns poison
to the caller, whose `printf` argument is `noundef` (`main`'s UB in the mutant `float_to_int_oor`).
The module `ftiMod` and the definitions of the statements are in
`LLVM2Lean/Tests/CaseStudies/F6/FloatToIntIR.lean`.

**Statement.** The value of a finite double is `FVM.IEEEFloat.toRat?`'s `±n/d` (`d` a power of two).
`to_i32_call`: the call returns `toI32 x`, the result of `fptosi` as the semantics computes it
(`FP.fptoi`). `toI32_eq`: that is, without the library's rounding code, `±⌊n/d⌋` when it fits in
`i32` and poison otherwise (Kit `fptoi_eq_toRat`). `to_i32_spec` (the card's): for `x` with
`-2^31 - 1 < x < 2^31` (`InI32`), the call returns `trunc x`, not poison; `to_i32_poison`: outside
(NaN and infinities included), poison (`LangRef c46feed:13380-13396`). The call is proved over owned
memory (`LLVM2Lean/Tests/CaseStudies/Ported/F6/FloatToInt.lean`) and read back here for a caller state whose memory
is well formed (`Mem.Wf`), through the port's equalities between its restated definitions and these
(`inI32_eq`, `trunc_eq`, `args_eq`, `post_eq`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B2 BenchProofs.B1 CaseStudies.Kit.FloatConv

namespace CaseStudies.F6.FloatToInt

/-! ## The mathematical side: `fptosi` through the rational value -/

theorem ratOf_den_pos {x : BitVec 64} {ng : Bool} {n d : Nat} (h : ratOf x = some (ng, n, d)) :
    0 < d := by
  unfold ratOf FVM.IEEEFloat.toRat? at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · omega
  · rw [← h.2.2]; exact Nat.two_pow_pos _

/-- **`toI32` without the rounding code**: `±⌊n/d⌋` when it fits in `i32`, poison otherwise. -/
theorem toI32_eq (x : BitVec 64) :
    toI32 x = match ratOf x with
      | some q => if -(2 : Int) ^ 31 ≤ truncQ q ∧ truncQ q < 2 ^ 31
          then .val (BitVec.ofInt 32 (truncQ q)) else .poison
      | none => .poison := by
  unfold toI32 ratOf
  rw [fptoi_double_eq]
  rcases FVM.IEEEFloat.toRat? FTy.double.fmt (FP.core .double x) with _ | q
  · rfl
  · show (match (if -(2 : Int) ^ 31 ≤ truncQ q ∧ truncQ q < 2 ^ 31
      then some (BitVec.ofInt 32 (truncQ q)) else none) with
      | some r => PVal.val r | none => .poison) = _
    by_cases hc : -(2 : Int) ^ 31 ≤ truncQ q ∧ truncQ q < 2 ^ 31
    · simp only [hc, and_self, ite_true]
    · simp only [hc, ite_false]

/-- **In range, the truncated value**: `-2^31 - 1 < x < 2^31` gives `trunc x`, not poison. -/
theorem toI32_of_inI32 {x : BitVec 64} (h : InI32 x) : toI32 x = .val (BitVec.ofInt 32 (trunc x)) := by
  obtain ⟨ng, n, d, hq, hr⟩ := h
  have hd := ratOf_den_pos hq
  rw [toI32_eq, trunc, hq]
  have : -(2 : Int) ^ 31 ≤ truncQ (ng, n, d) ∧ truncQ (ng, n, d) < 2 ^ 31 := by
    cases ng
    · simp only [truncQ, Bool.false_eq_true, ite_false] at hr ⊢
      have := (Nat.div_lt_iff_lt_mul hd).2 hr
      generalize n / d = k at this ⊢
      omega
    · simp only [truncQ, ite_true] at hr ⊢
      have := (Nat.div_lt_iff_lt_mul hd).2 hr
      generalize n / d = k at this ⊢
      omega
  simp only [this, and_self, ite_true]

/-- **Outside, poison**: a NaN, an infinity, or a value outside `(-2^31 - 1, 2^31)`. -/
theorem toI32_of_not_inI32 {x : BitVec 64} (h : ¬ InI32 x) : toI32 x = .poison := by
  rw [toI32_eq]
  rcases hq : ratOf x with _ | ⟨ng, n, d⟩
  · rfl
  · have hd := ratOf_den_pos hq
    have hr : ¬ (if ng then n < (2 ^ 31 + 1) * d else n < 2 ^ 31 * d) :=
      fun hr => h ⟨ng, n, d, hq, hr⟩
    have : ¬ (-(2 : Int) ^ 31 ≤ truncQ (ng, n, d) ∧ truncQ (ng, n, d) < 2 ^ 31) := by
      cases ng
      · simp only [truncQ, Bool.false_eq_true, ite_false] at hr ⊢
        have : ¬ n / d < _ := fun h' => hr ((Nat.div_lt_iff_lt_mul hd).1 h')
        generalize n / d = k at this ⊢
        omega
      · simp only [truncQ, ite_true] at hr ⊢
        have : ¬ n / d < _ := fun h' => hr ((Nat.div_lt_iff_lt_mul hd).1 h')
        generalize n / d = k at this ⊢
        omega
    simp only [this, ite_false]

/-! ## The call -/

section
variable {w : Who}

/-- **`to_i32` at `-O1`**: in any module whose function `g` is this `to_i32`, from any caller state
where it is not active and whose memory is well formed, the call returns `fptosi`'s result
`toI32 x` and keeps the caller's state, with no UB, no `unsupported` outcome and no divergence
(`ET`). -/
theorem to_i32_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃Post x s₀; ET⦄ := by
  rw [← CaseStudies.Ported.F6.FloatToInt.args_eq, ← CaseStudies.Ported.F6.FloatToInt.post_eq]
  exact ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.F6.FloatToInt.to_i32_call mdl g hg x tys
    s₀).le_wp o s hi ⟨hs, hg', hs ▸ hw⟩⟩

/-- **`to_i32_spec`** (the card's target): for a double `x` with `-2^31 - 1 < x < 2^31`, the call
returns `x` truncated toward zero, not poison, keeps the caller's state, and has no UB. -/
theorem to_i32_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (hx : InI32 x) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (BitVec.ofInt 32 (trunc x)))) ∧ St.Kept s₀ s; ET⦄ := by
  rw [← CaseStudies.Ported.F6.FloatToInt.inI32_eq] at hx
  rw [← CaseStudies.Ported.F6.FloatToInt.args_eq, ← CaseStudies.Ported.F6.FloatToInt.trunc_eq]
  exact ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.F6.FloatToInt.to_i32_spec mdl g hg x hx tys
    s₀).le_wp o s hi ⟨hs, hg', hs ▸ hw⟩⟩

/-- **Outside the range, poison** (a NaN, an infinity, or `x ≤ -2^31 - 1`, `x ≥ 2^31`): the call
still returns, with poison, and has no UB itself; the UB is the caller's, where the poison reaches
a `noundef` use. -/
theorem to_i32_poison (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (hx : ¬ InI32 x) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 .poison) ∧ St.Kept s₀ s; ET⦄ := by
  rw [← CaseStudies.Ported.F6.FloatToInt.inI32_eq] at hx
  rw [← CaseStudies.Ported.F6.FloatToInt.args_eq]
  exact ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.F6.FloatToInt.to_i32_poison mdl g hg x hx tys
    s₀).le_wp o s hi ⟨hs, hg', hs ▸ hw⟩⟩

end

/-! ## Witnesses and the mutant

`main`'s three calls of `to_i32` (`-123.9`, `2147483647.9`, `-2147483648.9`, the bits as the
`.ll` spells the last two) satisfy `InI32`, and `to_i32` returns `-123`, `INT_MAX` and `INT_MIN`
there. The mutant `float_to_int_oor` calls `to_i32(2147483648.0)` (`f0x41E0000000000000`) instead:
`InI32` fails there and the call returns poison, which reaches `printf`'s `noundef` argument. -/

theorem inI32_m123 : InI32 0xC05EF9999999999A#64 := ⟨true, _, _, rfl, by decide⟩
theorem inI32_max : InI32 0x41DFFFFFFFF9999A#64 := ⟨false, _, _, rfl, by decide⟩
theorem inI32_min : InI32 0xC1E00000001CCCCD#64 := ⟨true, _, _, rfl, by decide⟩

theorem toI32_m123 : toI32 0xC05EF9999999999A#64 = .val (-123#32) := by
  rw [toI32_of_inI32 inI32_m123]; decide
theorem toI32_max : toI32 0x41DFFFFFFFF9999A#64 = .val 0x7FFFFFFF#32 := by
  rw [toI32_of_inI32 inI32_max]; decide
theorem toI32_min : toI32 0xC1E00000001CCCCD#64 = .val 0x80000000#32 := by
  rw [toI32_of_inI32 inI32_min]; decide

/-- The mutant's operand, `2^31`, is out of range: `to_i32` returns poison there. -/
theorem toI32_oor : toI32 0x41E0000000000000#64 = .poison := by decide

theorem not_inI32_oor : ¬ InI32 0x41E0000000000000#64 := fun h => by
  have := toI32_of_inI32 h; rw [toI32_oor] at this; cases this

/-- The hypotheses of `to_i32_spec` hold: `ftiMod`'s own `to_i32` is function 0, and the empty
state has nothing active and a well-formed memory. -/
theorem to_i32_pre_empty :
    ftiMod.funcs[0]? = some ftiMod.f0 ∧ 0 ∉ stEmpty.active ∧ stEmpty.mem.Wf :=
  ⟨rfl, by simp [stEmpty], Mem.Wf.empty⟩

end CaseStudies.F6.FloatToInt
