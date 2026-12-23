import Equiv.Whole.RelF6Defs

/-!
# The relocation constant

The single definition of the aa relocation route's offset `relocK` and of the per-`malloc` premise
`RelocOk`, and of the two placement bounds of the relocated memory relation, `RelocLow` and
`ArgvLowBand`. It imports only
`RelF6Defs` (which imports only `F6`; it is needed for `ArgvAid`), so the oracle side (
`Rq6AA`), the memory relation (`RelF6AddrExcept`, the `MemF6` widening) and the
placement (`PlaceRelocF6`) share one copy of each without an import cycle. `RelF6Defs.PlaceInv`
cannot name the two bounds without a cycle; the `MemF6` widening carries them in `RelF6` or later.

A **relocated `malloc`** is a heap allocation whose Vellvm base `c` is `8 mod 16` (D-0039: LLVM2Lean's
`malloc` aligns to `16`). The relocation oracle answers `c + relocK`; every other answer is Vellvm's
address. `relocK ≡ 8 mod 16`, so `c + relocK` is `16`-aligned, and `relocK ≥ argvLow + 2^34` puts
the region above `argv`'s string and array.
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (VState MemMap)

set_option autoImplicit false

/-- **The relocation offset** (provisional value): `8 mod 16`, and at least `argvLow + 2^34`, so
past `argv`'s string (at `argvLow`, at most `2^32` bytes) and array (at `argvLow + 2^33`). Its
value is `2^46 + 2^34 + 8` (`relocK_eq`); it is irreducible, and read through the three facts below. -/
@[irreducible] def relocK : Nat := 70385924046856

theorem relocK_eq : relocK = 2 ^ 46 + 2 ^ 34 + 8 := by unfold relocK; decide
theorem relocK_mod : relocK % 16 = 8 := by rw [relocK_eq] <;> decide
theorem argv_le_relocK : F6.argvLow + 2 ^ 34 ≤ relocK := by rw [relocK_eq] <;> decide
theorem relocK_lt : relocK < 2 ^ 47 := by rw [relocK_eq] <;> decide

/-- **A relocated `malloc` of `n` bytes at Vellvm's address `c`**: `c` is `8 mod 16` (the D-0039
case), none of `[c, c + n)` is live in Vellvm, and the relocated block fits below the layout's top
(the capacity premise `c + n < 2^47 − relocK`). -/
def RelocOk (σ : VState) (n : Nat) (c : Int) : Prop :=
  0 ≤ c ∧ c % 16 = 8 ∧ (∀ j : Nat, j < n → ¬ F6.VLiveAt σ (Z.ofInt (c + j))) ∧
    c.toNat + n < 2 ^ 47 - relocK

/-- **The low bound of the relocated memory relation**: every alive mapped block outside `argv`
and the relocated set `R` ends at or below `argvLow` (what `PlaceOk` gives at its placement). The
single copy: `PlaceRelocF6.RelocHyp.low` and the `MemF6` widening use this definition. -/
def RelocLow (R : N → Prop) (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ¬ ArgvAid aid → ¬ R aid → μ.ι.blockOf aid = some (b, base) →
    m.meta? b = some k → k.live = .alive → k.addr.toNat + k.size ≤ F6.argvLow

/-- **`argv`'s band**: `argv`'s alive blocks end at or below `argvLow + 2^34` (`initAns6` puts the
string at `argvLow`, at most `2^32` bytes, and the array at `argvLow + 2^33`). The single copy, as
`RelocLow`. -/
def ArgvLowBand (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ArgvAid aid → μ.ι.blockOf aid = some (b, base) →
    m.meta? b = some k → k.live = .alive → k.addr.toNat + k.size ≤ F6.argvLow + 2 ^ 34

end Equiv.Whole.RelF6.Reloc
