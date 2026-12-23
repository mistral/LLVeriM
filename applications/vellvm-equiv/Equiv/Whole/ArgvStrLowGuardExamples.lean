import Equiv.Whole.ArgvStrLockExamples

/-!
# Rule 6 for F5's size guard

`StrLow.below` and `SbAbove` read only blocks of positive size (`0 < k.size →`). The unguarded
form is false: a zero-size code or label block whose answer is `0` is bump-placed at
`alignUp 16 floor` by `Mem.place`, and nothing bounds the number of blocks, so such a block can
lie past `argvLow`.

**Mutation** (`not_below_unguarded`): from `Mem.empty`, a code block of answer `2^46 - 1`, then two
label blocks of answer `0`, which land at `2^46` and `2^46 + 16`; then `argvSetupL`'s two blocks
(`setupMem`, string block `4` at `argvLow`). The unguarded F5 fails at block `3` (`2^46 + 16`).
The same memory is guarded-`StrLow 4` (`strLow_guarded`): the guard is exactly what excuses it.

**Instance** (`strLow_start_mainargs`): the guarded `StrLow` at the reached start configuration of
`mainargs.ll` at `oracleOf6`'s shape `ArgvStrSimExamples.oM`, string block `3`.

**Status:** proved by `decide +kernel` (no `native_decide`, no `sorry`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.GuardEx

open Equiv.Whole (ReachL)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start lowB strLow_of)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ExamplesRunF1 (mainargsM)

/-- A code block at `2^46 - 1`, then two labels of answer `0` (bump-placed past `argvLow`). -/
def m3 : Mem :=
  match Mem.empty.allocFunc (2 ^ 46 - 1) with
  | .ok (_, m1) => match m1.allocFunc 0 false true with
    | .ok (_, m2) => match m2.allocFunc 0 false true with
      | .ok (_, m) => m
      | _ => Mem.empty
    | _ => Mem.empty
  | _ => Mem.empty

/-- `m3` then `argvSetupL`'s string block (`4`, at `argvLow`) and array block. -/
def mCex : Mem := setupMem m3 "todo" argvLow (argvLow + 2 ^ 33)

theorem m3_size : m3.blocks.size = 4 := by decide +kernel

/-- The second label lies past `argvLow`: block `3`, size `0`, at `2^46 + 16`. -/
theorem meta3 : ∃ k, mCex.meta? 3 = some k ∧ k.size = 0 ∧ k.addr.toNat = argvLow + 16 := by
  refine ⟨_, rfl, ?_⟩; decide +kernel

/-- **Mutation**: the unguarded F5 fails on `mCex` at block `3`. -/
theorem not_below_unguarded :
    ¬ ∀ b k, b ∉ argvBlks 4 → mCex.meta? b = some k → k.addr.toNat + k.size ≤ argvLow := by
  intro h
  obtain ⟨k, hk, hs, ha⟩ := meta3
  have := h 3 k (by decide) hk
  omega

/-- The same memory is guarded-`StrLow 4`: only zero-size blocks pass `argvLow`. -/
theorem strLow_guarded : StrLow 4 mCex := by
  refine ⟨⟨_, rfl, by decide +kernel⟩, fun b k hb hk hpos => ?_⟩
  have hlt : b < mCex.blocks.size := by
    unfold Mem.meta? at hk
    rcases Array.getElem?_eq_some_iff.mp hk with ⟨hl, _⟩; exact hl
  have h0 : ∀ b < 6, b ∉ argvBlks 4 → ∀ k, mCex.meta? b = some k → k.size = 0 := by
    decide +kernel
  have hs : mCex.blocks.size = 6 := by decide +kernel
  rw [hs] at hlt
  exact absurd (h0 b hlt hb k hk) (Nat.pos_iff_ne_zero.mp hpos)

/-- **Instance**: the guarded `StrLow` at `mainargs.ll`'s reached start configuration. -/
theorem strLow_start_mainargs :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ StrLow 3 x.2.mem := by
  cases h : start? mainargsM "todo" oM with
  | none => exact absurd h (by decide +kernel)
  | some x =>
    refine ⟨x, reach_start h, strLow_of ?_⟩
    have hb : (start? mainargsM "todo" oM).all (lowB 3 ·.2.mem) = true := by decide +kernel
    rw [h] at hb; exact hb

end Equiv.Whole.ArgvStrEq.GuardEx
