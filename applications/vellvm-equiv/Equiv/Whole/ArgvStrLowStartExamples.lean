import Equiv.Whole.ArgvStrLowGuardExamples
import Equiv.Whole.ArgvStrLowStart

/-!
# Rule 6 for the start

`ArgvStrLowStart.strLowStart` proves `StrLowStartStmt` from `lowOcc_initModule6` (alive ranges
low), the new all-alive invariant `aliveAll_initModule` and the oracle's `argv` answers.

**Instances** (corpus `mainargs.ll`, at `oracleOf6`'s shape `ArgvStrSimExamples.oM`):
* `aliveAll_s1M`: `aliveAll_initModule` at the real `initModule` run (`init_mainargs`);
* `below_s1M`: `below_of_lowOcc` at that state;
* `strLow_start`: the guarded `StrLow` at the reached start configuration (string block `3`).

**Mutations:**
* `not_strLow_oZ`: at an oracle answering `0` for `argv` (not `oracleOf6`'s answers), the reached
  start's string block is bump-placed at `48`, and `StrLow 3` fails at `sbAddr`.
* `lowOcc_not_below`: `LowOcc` alone does not bound a block: a freed block of size `8` at
  `argvLow` occupies no address, so the memory is `LowOcc` and not `AliveAll`, and the bound of
  `below_of_lowOcc` fails. `AliveAll` is the load-bearing premise.

**Status:** proved; kernel evaluation only (`decide +kernel`), no `native_decide`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.StartEx

open Equiv.Whole (ReachL)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.MemF6InitArgvHigh (LowOcc)
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start)
open Equiv.Whole.ArgvStrSimExamples (oM s1M init_mainargs lowOcc_s1M size_s1M)
open Equiv.Whole.ExamplesRunF1 (mainargsM)

/-- **Instance** (the all-alive invariant): `initModule mainargsM`'s state at `oM` is all alive,
through `aliveAll_initModule` at the real run. -/
theorem aliveAll_s1M : AliveAll s1M.mem := aliveAll_initModule init_mainargs

/-- `aliveAll_s1M` is not vacuous: `s1M` has three blocks. -/
example : s1M.mem.blocks.size = 3 := size_s1M

/-- **Instance**: `below_of_lowOcc` at `s1M` (`LowOcc` from `lowOcc_s1M`). -/
theorem below_s1M {b : BlockId} {k : BlockMeta} (hk : s1M.mem.meta? b = some k)
    (hpos : 0 < k.size) : k.addr.toNat + k.size ≤ argvLow :=
  below_of_lowOcc lowOcc_s1M aliveAll_s1M hk hpos

/-- **Instance**: the guarded `StrLow` at `mainargs.ll`'s reached start at `oracleOf6`'s shape. It
re-exports `GuardEx.strLow_start_mainargs` (kernel evaluation of the conclusion); it is not a run of
`strLowStart`, whose `StrCtx` needs `RunHypF6` at the program. -/
theorem strLow_start : ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ StrLow 3 x.2.mem :=
  GuardEx.strLow_start_mainargs

/-- An oracle that answers `0` everywhere, `argv`'s two answers included (not `oracleOf6`'s). -/
def oZ : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- **Mutation** (the oracle's `argv` answers, `initAns6_argv`): at `oZ` the reached start's string
block `3` is bump-placed at `48`, not at `argvLow`, so `StrLow 3` fails. -/
theorem not_strLow_oZ :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oZ x ∧ ¬ StrLow 3 x.2.mem := by
  cases h : start? mainargsM "todo" oZ with
  | none => exact absurd h (by decide +kernel)
  | some x =>
    refine ⟨x, reach_start h, fun hS => ?_⟩
    obtain ⟨k, hk, ha⟩ := hS.sbAddr
    have h48 : (start? mainargsM "todo" oZ).all
        (fun x => x.2.mem.meta? 3 |>.all fun k => k.addr.toNat == 48) = true := by
      decide +kernel
    rw [h] at h48
    simp only [Option.all_some, hk, beq_iff_eq] at h48
    rw [h48] at ha
    exact absurd ha (by decide)

/-- A memory with a freed block of size `8` at `argvLow`. -/
def mF : Mem :=
  match Mem.empty.allocGlobal 8 8 false argvLow with
  | .ok (_, m) => m.setLive 1 .freed
  | _ => Mem.empty

/-- **Mutation** (`AliveAll` in `below_of_lowOcc`): `mF` is `LowOcc` (a freed block occupies no
address), yet its block `1` has positive size and ends past `argvLow`. -/
theorem lowOcc_not_below : LowOcc mF ∧ ¬ AliveAll mF ∧
    ¬ ∀ b k, mF.meta? b = some k → 0 < k.size → k.addr.toNat + k.size ≤ argvLow := by
  refine ⟨?_, ?_, ?_⟩
  · show ∀ r ∈ mF.occupied, _
    decide +kernel
  · intro h
    have := h 1 _ rfl
    exact absurd this (by decide +kernel)
  · intro h
    have := h 1 _ rfl (by decide +kernel)
    exact absurd this (by decide +kernel)

end Equiv.Whole.ArgvStrEq.StartEx
