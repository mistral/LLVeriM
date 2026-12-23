import Equiv.Whole.MemF6InitArgvHigh
import Equiv.Whole.ExamplesRunF1

/-!
# Rule 6 for `MemF6InitF6.ArgvBlocksHigh`

`ArgvBlocksHigh mem` (`memF6_init_argc(_ext/_str)`'s
premise `hAH`) says the last two blocks of `mem` sit at or above `F6.argvLow`. These examples run
`mainSetupL` on the corpus program `mainargs.ll` (`i32 @main(i32, ptr)`, no globals, one function
with one label block, so `initTicks = 2` and `argvSetupL` reads the answers at counters 2 and 3).

* **Instance** `argvBlocksHigh_mainargs`: at the oracle `oHigh`, whose argv answers are
  `initAns6`'s (`argvLow`, `argvLow + 2^33`), the memory `mainSetupL` returns satisfies
  `ArgvBlocksHigh`.
* **Mutation** `not_argvBlocksHigh_mainargs_low`: at `oLow`, the same oracle except that argv's two
  reads are answered low (`16384`, `32768`), the run still succeeds but `ArgvBlocksHigh` fails.
  So `hAH` is not implied by the run alone; it needs the witness oracle's argv answers (`ho`),
  which is what `MemF6InitArgvHigh.argvBlocksHigh_of_run` uses.

The proofs evaluate the run in the kernel through the Boolean check `highB` (`highB_iff`).
`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.MemF6InitArgvHighExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.MemF6InitF6 (ArgvBlocksHigh)

set_option autoImplicit false

/-- `ArgvBlocksHigh` as a Boolean over `mem`'s blocks. -/
def highB (mem : Mem) : Bool :=
  (List.range mem.blocks.size).all fun b =>
    decide (b + 2 < mem.blocks.size) || match mem.meta? b with
      | some k => decide (Equiv.Whole.F6.argvLow ≤ k.addr.toNat)
      | none => true

theorem highB_iff (mem : Mem) : highB mem = true ↔ ArgvBlocksHigh mem := by
  constructor
  · intro h b k hs hk
    have hb := Mem.meta?_lt hk
    have := List.all_eq_true.1 h b (List.mem_range.2 hb)
    rw [hk] at this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · exact h
  · intro h
    refine List.all_eq_true.2 fun b hb => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hs : b + 2 < mem.blocks.size
    · exact .inl hs
    · right
      split
      · rename_i k hk; exact decide_eq_true (h b k (by omega) hk)
      · rfl

/-- `mainSetupL`'s final memory on `mainargs.ll` at `o`, if the run returns. -/
def memMA (o : Orc) : Option Mem :=
  letI : Who := Who.main
  match ((Equiv.Sim.L.mainSetupL mainargsM 0 "todo" : M CallTarget).run o St.init) with
  | .ret [] (.ok _, s) => some s.mem
  | _ => none

/-- `initAns6`'s shape on `mainargs.ll`: `@main`'s address, its label block (`0`), then argv's. -/
def oHigh : Orc :=
  Orc.ofList [4096, 0, Equiv.Whole.F6.argvLow, Equiv.Whole.F6.argvLow + 2 ^ 33] []

/-- `oHigh` with argv's two reads answered low. -/
def oLow : Orc := Orc.ofList [4096, 0, 16384, 32768] []

/-- **Instance**: at `initAns6`'s argv answers, `mainSetupL`'s memory meets `ArgvBlocksHigh`. -/
theorem argvBlocksHigh_mainargs : ∃ mem, memMA oHigh = some mem ∧ ArgvBlocksHigh mem := by
  have h : (memMA oHigh).map highB = some true := by decide +kernel
  match hm : memMA oHigh, h with
  | some mem, h => exact ⟨mem, rfl, (highB_iff mem).1 (Option.some.inj h)⟩

/-- **Mutation**: with argv's reads answered low, the run still returns, and `ArgvBlocksHigh`
fails. -/
theorem not_argvBlocksHigh_mainargs_low : ∃ mem, memMA oLow = some mem ∧ ¬ ArgvBlocksHigh mem := by
  have h : (memMA oLow).map highB = some false := by decide +kernel
  match hm : memMA oLow, h with
  | some mem, h =>
    exact ⟨mem, rfl, fun hA => by
      have := (highB_iff mem).2 hA
      rw [Option.some.inj h] at this; cases this⟩

end Equiv.Whole.MemF6InitArgvHighExamples
