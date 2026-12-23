import Equiv.Whole.ExamplesRun
import Equiv.Differences.MemKit
import Equiv.Whole.GlueF4

/-!
# Instance and mutation of `MallocBound` (H2)

`GlueF4.MallocBound` (F3's `RunHypF3.MemBound` for `malloc`, a `RunHypF4` conjunct), the run
hypothesis that keeps Vellvm's `malloc`s inside LLVM2Lean's memory, on two
hand-written programs of `docs/hypotheses/f4-examples/` that differ only in `malloc`'s size:

| program | `malloc` of | Vellvm (`*.vellvm-i.json`) | LLVM2Lean at `Orc.zero` |
|---|---|---|---|
| `mallocsmall.ll` | `4` | `i32 7` | `ret 7` (`small_ret`) |
| `mallocbig.ll` | `2^63` | timeout (materialises `2^63` bytes): not observed | UB "null pointer dereference" (`big_why`) |

Both are in F4 and in F4fr (`inF4_*`, `inF4fr_*`), so the decider does not
exclude the big one: `libArgsOk` asks only a `malloc` literal `> 0`. LLVM2Lean's `Mem.malloc`
returns null for a size `≥ Mem.maxAlloc = 2^63` whatever the oracle answers
(IR/Memory/Mem.lean:1287-1290), at `Orc.zero` too, which is `LibOk` (`Whole.libOk_zero`); the
store through null is UB. Vellvm's `handle_malloc` checks no size, but its run of `mallocbig.ll`
times out, so Vellvm's outcome on it is not observed; the mutation shows LLVM2Lean's side only. So `LibOk` alone does not
make the two agree, and `RunHypF4` carries `MallocBound`: `mallocsmall.ll` is its instance (one
`4`-byte block, `mallocBound_small`), `mallocbig.ll` its mutation (a `2^63`-byte block, the request
breaks `< 2^63` at the first instruction, `not_mallocBound_big`). Both are proved in
`Equiv/Whole/AllocF4Reach.lean` on `Reach4`, which needs the run lemmas this file does not import.
Vellvm's side is the recorded run (`mallocsmall.vellvm-i.json`: `i32 7`; Vellvm's `malloc(4)`
is also proved non-null in the kernel by `Equiv.Differences.Vellvm.D0047.obs_runV_D0047`). The
`2^63` case is not provable by evaluation (as D-0036's: Vellvm materialises every byte), so the
mutation is shown on LLVM2Lean's side, in the kernel, with the `.vellvm-i.json` timeout and the
code reading of D-0036 for Vellvm (`handle_malloc` checks no size).
-/

namespace Equiv.Whole.AllocF4Examples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `mallocsmall.ll`: the instance -/

def smallP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/mallocsmall.v.ast"
def smallM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/mallocsmall.ll"

theorem inF4_small : Equiv.Fragment.InF4 smallP := by decide +kernel
theorem inF4fr_small : Equiv.Fragment.InF4fr smallP := by decide +kernel

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: `malloc(4)` succeeds and `main` returns `i32 7`. -/
theorem small_ret : retOf (Exec.run {} smallM (Exec.callSetup smallM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-! ## `mallocbig.ll`: the mutation -/

def bigP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/mallocbig.v.ast"
def bigM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/mallocbig.ll"

theorem inF4_big : Equiv.Fragment.InF4 bigP := by decide +kernel
theorem inF4fr_big : Equiv.Fragment.InF4fr bigP := by decide +kernel

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero` (a `LibOk` oracle): `malloc(2^63)` is null, so the store is UB. -/
theorem big_why : ubOf (Exec.run {} bigM (Exec.callSetup bigM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "null pointer dereference" := by decide +kernel

/-- **The mutation at the entry point**: LLVM2Lean's run of `mallocbig.ll` at `Orc.zero` ends in
UB, although `Orc.zero` is `LibOk`; the null comes from the size, not from an oracle answer. -/
theorem big_ub_at_libOk :
    LibOk bigM "mallocbig.ll" Orc.zero ∧
    ∃ evs s, runAt {} bigM 0 [] Orc.zero = .ret evs (.error (.ub "null pointer dereference"), s) :=
  ⟨libOk_zero _ _, runAt_ub big_why⟩

end Equiv.Whole.AllocF4Examples
