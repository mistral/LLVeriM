/-!
# Binary formats

A binary floating-point format is Lean core's `Float.Model.Format`: its number of stored fraction
bits (`mantissaBitsWithoutImplicit`, the significand's bits without the implicit leading bit) and
its number of exponent bits. A value of a format is its encoding, `Bits fmt`: the sign bit, the
biased exponent field and the fraction field, from the top (IEEE 754-2019 §3.4).

The formats here are the binary interchange formats of IEEE 754-2019 §3.6 that languages use,
and `bfloat16`, which follows the standard's rules for its parameters without being one of its
interchange formats.

**Credits.** The binary interchange formats and their encoding are IEEE 754-2019's (§3.4, §3.6),
and a format is Lean core's `Float.Model.Format`. `bfloat16` (Brain Floating Point) was first
introduced in Google's DistBelief and TensorFlow (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-- The encoding of a value of format `fmt`: `fmt.numBits` bits, the sign bit on top, then the
exponent field, then the fraction field. -/
abbrev Bits (fmt : Format) : Type := BitVec fmt.numBits

/-- `binary16`: 10 fraction bits, 5 exponent bits. -/
abbrev binary16 : Format where
  mantissaBitsWithoutImplicit := 10
  exponentBits := 5

/-- `bfloat16`: the top half of `binary32`, 7 fraction bits and 8 exponent bits. -/
abbrev bfloat16 : Format where
  mantissaBitsWithoutImplicit := 7
  exponentBits := 8

/-- `binary32`: 23 fraction bits, 8 exponent bits (Lean's `Format.binary32`). -/
abbrev binary32 : Format := Format.binary32

/-- `binary64`: 52 fraction bits, 11 exponent bits (Lean's `Format.binary64`). -/
abbrev binary64 : Format := Format.binary64

/-- `binary128`: 112 fraction bits, 15 exponent bits. -/
abbrev binary128 : Format where
  mantissaBitsWithoutImplicit := 112
  exponentBits := 15

/-- **Formats are equal when their two widths are.** Provisional: no language uses it yet. The
other fields of a format are proofs. A conversion decides it, to keep a value converted to its own
format; the decision reduces in the kernel, so that `decide` checks a concrete program that
converts. -/
instance instDecidableEqFormat : DecidableEq Format := fun f g =>
  if h : f.mantissaBitsWithoutImplicit = g.mantissaBitsWithoutImplicit ∧
      f.exponentBits = g.exponentBits then
    isTrue (by
      cases f; cases g; obtain ⟨h₁, h₂⟩ := h; simp only at h₁ h₂; subst h₁; subst h₂; rfl)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl⟩))

/-- **A format widens to another.** Provisional: no language uses it yet. `g` widens to `f` when
`f` has at least the fraction bits and the exponent bits of `g`. Then every value of `g` is a
value of `f`: `f`'s precision is at least `g`'s, its largest exponent at least `g`'s, and its least
exponent `minExponent` at most `g`'s, so that a conversion from `g` to `f` at round to nearest,
ties to even, is exact. The two widths
are both needed: neither of `binary16` (10 and 5 bits) and `bfloat16` (7 and 8 bits) widens to
the other, the first having more precision and the second more range. Every format widens to
itself. -/
def _root_.Float.Model.Format.Widens (g f : Format) : Prop :=
  g.mantissaBitsWithoutImplicit ≤ f.mantissaBitsWithoutImplicit ∧
    g.exponentBits ≤ f.exponentBits

/-- Provisional: no language uses it yet. Whether a format widens to another is decided on the
widths. -/
instance (g f : Format) : Decidable (g.Widens f) := inferInstanceAs (Decidable (_ ∧ _))

end FVM.IEEEFloat
