import Equiv.Whole.CalleeEntryF6
import Equiv.Whole.CallArgsF6Examples

/-!
# Rule 6 for `CalleeEntryF6.R_F6_callee_entry6`

`R_F6_callee_entry6` differs from `R_F6_callee_entry` only in its arguments' premise `hAL`
(`ArgsLiveF6` for `ArgsLiveF4`). On `CallArgsF6Examples`' state (a dead stack block `1` at 4096, the
argument `(4096, some [1])` / `.ptr ⟨1,0,[]⟩`, the shape of `dangle_stack.ll`'s dangling `%p`):

* **Instance** `entry6_hAL_dangling`: `R_F6_callee_entry6`'s `hAL` holds;
* **Mutation** `entry_hAL_dangling_fails`: `R_F6_callee_entry`'s `hAL` fails, so part (a) at
  `ArgsLiveF4` could not enter a callee passed a dangling stack pointer;
* **Mutation** `entry6_hAL_unlogged_heap_fails`: the weakened premise still rejects an unlogged heap
  block (it is not vacuous).
-/

namespace Equiv.Whole.CalleeEntryF6Examples

open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.CallArgsF6Examples (memD argsD wsD)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)

theorem entry6_hAL_dangling (x : VPos) (sz al : N) (hx : x.log 1 = some ⟨Z.ofInt 4096, sz, al⟩) :
    Equiv.Whole.CallArgsF6.ArgsLiveF6 (μAt 4096) x memD argsD wsD :=
  Equiv.Whole.CallArgsF6Examples.argsLiveF6_dangling x sz al hx

theorem entry_hAL_dangling_fails (x : VPos) :
    ¬ Equiv.Whole.RelF4.ArgsLiveF4 (μAt 4096) x memD argsD wsD :=
  Equiv.Whole.CallArgsF6Examples.not_argsLiveF4_dangling x

theorem entry6_hAL_unlogged_heap_fails (x : VPos) (hx : x.log 1 = none) :
    ¬ Equiv.Whole.CallArgsF6.ArgsLiveF6 (μAt 4096) x (mem1 (blk (.heap .malloc))) argsD wsD :=
  Equiv.Whole.CallArgsF6Examples.not_argsLiveF6_unlogged_heap x hx

end Equiv.Whole.CalleeEntryF6Examples
