import Equiv.Whole.ArgvStrLow
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.ArgvStrSimExamples

/-!
# Rule-6 examples for F5 of the argv string lock (`ArgvStrLow`)

An instance and mutations of the invariant's step `strLow_step`. The examples use a three-block
memory `m0` shaped like `mainSetupG`'s state:

* block 0 is a code block at `4096`, size 8, ending far below `argvLow`;
* block 1, the string block `sb`, is at `argvLow`, size 5;
* block 2, `sb + 1`, is at `argvLow + 2 ^ 33`.

**Instance.** `m0` satisfies `StrLow 1` (`strLow_m0`). A step that pushes a block ending below
`argvLow` (`mLow`) keeps every address and size (`AddrSizeKept`) and adds only low blocks
(`NewLow`), and `strLow_step` gives `StrLow 1` after it (`strLow_mLow`).

**Mutations.**

* (c) A step that pushes a block overlapping `argvLow` (`mHigh`) breaks `NewLow`, and the
  memory after it is not `StrLow 1` (`not_newLow_mHigh`, `not_strLow_mHigh`): the hypothesis
  `NewLow` of `strLow_step` is needed.
* (b) A step that moves block 0 to `argvLow` (`mMoved`) breaks `AddrSizeKept`, and the memory
  after it is not `StrLow 1` (`not_kept_mMoved`, `not_strLow_mMoved`), though it adds no block
  (`newLow_mMoved`): the hypothesis `AddrSizeKept` is needed.
* The string block itself is excused: block 2 (`sb + 1`) is above `argvLow` in `m0`, which is
  still `StrLow 1`; the same memory read with string block 0 is not (`not_strLow_m0_0`).

**Reached.**

* **Reached** (`strLow_mainargs_all`, `strLow_alloca_all`): the guarded `StrLow 3` at **every**
  `ReachL` configuration of the `"todo"` run of `mainargs.ll` (at `oracleOf6`'s shape `oM`) and of
  `argc_alloca.ll` (at `oA (2^20)`, a low `alloca` answer; the new block is `alloca_block_low`),
  by kernel evaluation over a closed list (`strLow_onRun`).
* **Reached mutation** (`not_strLow_alloca_high`): at `oA (argvLow + 2^34)` the reached start is
  `StrLow 3` and the reached configuration after the `alloca` is not: F4's placement is needed.

**Status:** proved, by `decide +kernel` and the laws of `Mem.meta?` (no `native_decide`, no
`sorry`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.LowEx

open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.ArgvStrEq.LockEx (lowB strLow_of)

/-- A block's metadata at an address, with a size. -/
def blk (a : Nat) (n : Nat) (kd : Kind := .stack) : BlockMeta :=
  { size := n, align := 1, addr := BitVec.ofNat 64 a, kind := kd, live := .alive }

/-- **The start memory**: a code block low, the string block at `argvLow`, `sb + 1` above it. -/
def m0 : Mem :=
  { blocks := #[blk 4096 8 .func, blk argvLow 5 .global, blk (argvLow + 2 ^ 33) 9 .global],
    contents := ∅, frames := [] }

/-- `m0` after a step that pushes `k` (an allocation). The `mark` value is arbitrary:
`StrLow`, `AddrSizeKept` and `NewLow` read `Mem.meta?` only, so nothing here reads it. -/
def pushed (k : BlockMeta) : Mem := { m0 with blocks := m0.blocks.push k, mark := 2 ^ 64 }

/-- An allocation ending below `argvLow`. -/
def mLow : Mem := pushed (blk 8192 16)

/-- An allocation that overlaps `argvLow`. -/
def mHigh : Mem := pushed (blk (argvLow - 8) 16)

/-- `m0` with block 0 moved to `argvLow`. -/
def mMoved : Mem :=
  { m0 with blocks := m0.blocks.set! 0 (blk argvLow 8 .func) }

/-! ## Pushing a block keeps the old ones and adds only it -/

theorem kept_pushed (k : BlockMeta) : AddrSizeKept m0 (pushed k) := by
  intro b k0 hk
  refine ⟨k0, ?_, rfl, rfl⟩
  unfold pushed
  rw [Mem.meta?_push]
  have hb : b < m0.blocks.size := Mem.meta?_lt hk
  have hne : b ≠ m0.blocks.size := Nat.ne_of_lt hb
  simp only [hne, ite_false]
  exact hk

theorem new_pushed {k k' : BlockMeta} {b : BlockId} (hb : m0.blocks.size ≤ b)
    (hk : (pushed k).meta? b = some k') : k' = k := by
  unfold pushed at hk
  rw [Mem.meta?_push] at hk
  by_cases he : b = m0.blocks.size
  · simp only [he, ite_true] at hk; cases hk; rfl
  · simp only [he, ite_false] at hk
    have hlt : b < m0.blocks.size := Mem.meta?_lt hk
    exact absurd hb (Nat.not_le.mpr hlt)

/-! ## The instance -/

theorem strLow_m0 : StrLow 1 m0 := strLow_of (by decide +kernel)

theorem newLow_mLow : NewLow m0 mLow := by
  intro b k' hb hk _
  rw [new_pushed hb hk]
  decide +kernel

theorem strLow_mLow : StrLow 1 mLow := strLow_step strLow_m0 (kept_pushed _) newLow_mLow

/-- The instance is not vacuous: `mLow` has the new block. -/
example : mLow.meta? 3 = some (blk 8192 16) := by decide +kernel

/-! ## Mutation (c): a new block over `argvLow` -/

theorem not_newLow_mHigh : ¬ NewLow m0 mHigh := by
  intro h
  have := h 3 (blk (argvLow - 8) 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem not_strLow_mHigh : ¬ StrLow 1 mHigh := by
  intro ⟨_, h⟩
  have := h 3 (blk (argvLow - 8) 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-! ## Mutation (b): an old block moved to `argvLow` -/

theorem newLow_mMoved : NewLow m0 mMoved := by
  intro b k' hb hk _
  have hlt : b < mMoved.blocks.size := Mem.meta?_lt hk
  have : mMoved.blocks.size = m0.blocks.size := by decide +kernel
  omega

theorem not_kept_mMoved : ¬ AddrSizeKept m0 mMoved := by
  intro h
  obtain ⟨k', hk', ha, -⟩ := h 0 (blk 4096 8 .func) (by decide +kernel)
  have e : mMoved.meta? 0 = some (blk argvLow 8 .func) := by decide +kernel
  rw [e] at hk'
  cases hk'
  revert ha
  decide +kernel

theorem not_strLow_mMoved : ¬ StrLow 1 mMoved := by
  intro ⟨_, h⟩
  have := h 0 (blk argvLow 8 .func) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-! ## The excused blocks are exactly the string block's -/

theorem not_strLow_m0_0 : ¬ StrLow 0 m0 := by
  intro ⟨_, h⟩
  have := h 2 (blk (argvLow + 2 ^ 33) 9 .global) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert this
  decide +kernel

/-! ## Every reached configuration -/

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start closedB trace reach_mem mem_trace at? reach_at
  lowB strLow_of)

/-- `StrLow sb` on the whole run at `file` in at most `fuel` steps, a closed list, as a check. -/
def lowRunB (m : Module) (o : Orc) (sb : BlockId) (file : String) (fuel : Nat) : Bool :=
  match start? m file o with
  | some x0 => closedB m o (trace m o fuel x0) && (trace m o fuel x0).all (lowB sb ·.2.mem)
  | none => false

/-- **`StrLow sb` at every reached configuration**, from `lowRunB`. -/
theorem strLow_onRun {m : Module} {o : Orc} {sb : BlockId} {file : String} {fuel : Nat}
    (h : lowRunB m o sb file fuel = true) :
    ∀ x, ReachL m 0 (argcArgsL file) o x → StrLow sb x.2.mem := by
  unfold lowRunB at h
  split at h
  · rename_i x0 h0
    simp only [Bool.and_eq_true] at h
    intro x hx
    exact strLow_of (List.all_eq_true.mp h.2 x (reach_mem h0 (mem_trace fuel x0) h.1 x hx))
  · cases h

open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM)

/-- **Instance**: the guarded `StrLow 3` at **every** `ReachL` configuration of `mainargs.ll`'s
`"todo"` run at `oracleOf6`'s shape `oM` (5 configurations, a closed list). -/
theorem strLow_mainargs_all :
    ∀ x, ReachL mainargsM 0 (argcArgsL "todo") oM x → StrLow 3 x.2.mem :=
  strLow_onRun (fuel := 20) (by decide +kernel)

/-- `argc_alloca.ll`: `%p = alloca i32; store i32 %argc, ptr %p; %v = load i32, ptr %p;
ret i32 %v`. Its run adds a block after `argvSetupL`. -/
def aM : Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_alloca.ll"

/-- `oracleOf6`'s shape at `argc_alloca.ll` (`initTicks aM = 2`): `argv`'s answers at ticks 2 and
3, then the `alloca`'s answer `t` at tick 4. -/
def oA (t : Nat) : Orc :=
  ⟨fun n => if n = 2 then argvLow else if n = 3 then argvLow + 2 ^ 33 else if n = 4 then t else 0,
    fun _ => 0⟩

/-- **Instance**: with a low `alloca` answer (`2^20`), `StrLow 3` holds at every reached
configuration of `argc_alloca.ll` (8 configurations, a closed list), the ones after the new block
included. -/
theorem strLow_alloca_all :
    ∀ x, ReachL aM 0 (argcArgsL "todo") (oA (2 ^ 20)) x → StrLow 3 x.2.mem :=
  strLow_onRun (fuel := 20) (by decide +kernel)

/-- The instance is not vacuous: the second reached configuration has the `alloca`'s block `5`,
of size 4, at `2^20`. -/
theorem alloca_block_low : ∃ x, at? aM "todo" (oA (2 ^ 20)) 2 = some x ∧
    (x.2.mem.meta? 5).map (fun k => (k.addr.toNat, k.size)) = some (2 ^ 20, 4) := by
  cases h : at? aM "todo" (oA (2 ^ 20)) 2 with
  | none => exact absurd h (by decide +kernel)
  | some x =>
    refine ⟨x, rfl, ?_⟩
    have hb : (at? aM "todo" (oA (2 ^ 20)) 2).all
        (fun x => (x.2.mem.meta? 5).map (fun k => (k.addr.toNat, k.size)) == some (2 ^ 20, 4)) =
        true := by decide +kernel
    rw [h] at hb; simpa using hb

/-- **Mutation** (the `alloca`'s answer, i.e. F4's placement): with the answer `argvLow + 2^34`,
`StrLow 3` holds at the reached start and fails at the reached configuration after the `alloca`,
whose block `5` (size 4) lies above `argvLow`. -/
theorem not_strLow_alloca_high :
    (∀ x, start? aM "todo" (oA (argvLow + 2 ^ 34)) = some x → StrLow 3 x.2.mem) ∧
    ∃ x, ReachL aM 0 (argcArgsL "todo") (oA (argvLow + 2 ^ 34)) x ∧ ¬ StrLow 3 x.2.mem := by
  refine ⟨fun x h => strLow_of ?_, ?_⟩
  · have hb : (start? aM "todo" (oA (argvLow + 2 ^ 34))).all (lowB 3 ·.2.mem) = true := by
      decide +kernel
    rw [h] at hb; exact hb
  cases h : at? aM "todo" (oA (argvLow + 2 ^ 34)) 2 with
  | none => exact absurd h (by decide +kernel)
  | some x =>
    refine ⟨x, reach_at h, fun hS => ?_⟩
    have hb : (at? aM "todo" (oA (argvLow + 2 ^ 34)) 2).all (fun x => match x.2.mem.meta? 5 with
        | some k => decide (0 < k.size) && decide (argvLow < k.addr.toNat + k.size)
        | none => false) = true := by decide +kernel
    rw [h] at hb
    simp only [Option.all_some] at hb
    split at hb
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have := hS.below 5 k (by decide) hk hb.1
      omega
    · cases hb

end Equiv.Whole.ArgvStrEq.LowEx
