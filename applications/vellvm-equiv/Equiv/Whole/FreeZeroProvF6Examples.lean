import Equiv.Whole.FreeZeroProvF6
import Equiv.Whole.FreeSiteF6
import Equiv.Whole.RelF6Examples

/-!
# Rule-6 pair for `FreeZeroProvF6`

`freeZeroCall_sim6`'s operand premise `hzero` asks for a local holding `(addr, some [aid])` with
`addr = 0` and `¬ ArgvAid aid`. Its LLVM2Lean content is `FreeZeroAddrF6.addr?_zero`: under
`MemF6.addr` (`AddrAgreeNoArgv`) the related `.val` pointer has address `0`, so `Libc.freeChecked`
frees `Ptr.null`'s address.

* **Instance** `zeroProvArg_q`: `%q = (0, some [3])` is a `FreeSiteF6.FreeZeroProvArg` operand, and
  allocation `3` is not `argv`'s (`not_argvAid_3`).
* **Instance** `addr_zero_μ3`: allocation `3` at Vellvm base `4096`, its block at LLVM2Lean address
  `4096` (`RelF6.Examples.μ3At 4096`, `mem1 (blk .stack)`). `AddrAgreeNoArgv` holds there, the pointer
  `PtrRel`-related to `(0, some [3])` is `.val ⟨1, -4096, []⟩`, and its address is `0`. This is
  `addr?_zero`'s situation with its conclusion computed.
* **Mutation** `addr_argv_nonzero` (`¬ ArgvAid` dropped): allocation `1` is `argv`'s, at Vellvm base
  `8` and LLVM2Lean address `4096` (the oracle's placement, `RelF6.Examples.addr_argv_ok`). The
  state still satisfies `AddrAgreeNoArgv`, but the pointer related to `(0, some [1])` has address
  `4088`, not `0`, so LLVM2Lean's `free` is not the null free. This is why the arm takes
  `hAS : PtrOpStepF6.ArgvSealedOpd p F`, whose rule-6 pair is `PtrOpStepF6`'s.
-/

namespace Equiv.Whole.FreeZeroProvF6Examples

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6 (ArgvAid AddrAgreeNoArgv)
open LLVM2Lean.IR (PPtr Ptr)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

private def y : raw_id := .Name (string.ofString "q")

/-- **Instance of the operand**: `%q` holds `(0, some [3])`. -/
theorem zeroProvArg_q :
    Equiv.Whole.FreeSiteF6.FreeZeroProvArg
      (Maps.add y (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 3]))) Maps.empty)
      (.EXP_Ident (.ID_Local y)) :=
  ⟨y, Z.ofInt 0, N.ofNat 3, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl⟩

/-- Allocation `3` is not one of `argv`'s. -/
theorem not_argvAid_3 : ¬ ArgvAid (N.ofNat 3) := by unfold ArgvAid; decide

/-- LLVM2Lean's pointer related to `(0, some [aid])` at block `1`, Vellvm base `b0`. -/
def q0 (b0 : Int) : Ptr := ⟨1, BitVec.ofInt 64 ((Z.ofInt 0).toInt - (Z.ofInt b0).toInt), []⟩

/-- **Instance of `addr?_zero`'s situation**: `AddrAgreeNoArgv` holds, `(0, some [3])` is related to
`.val (q0 4096)`, and its address is `0`. -/
theorem addr_zero_μ3 :
    AddrAgreeNoArgv (Equiv.Whole.RelF6.Examples.μ3At 4096).ι (mem1 (blk .stack)) ∧
      PtrRel (Equiv.Whole.RelF6.Examples.μ3At 4096).ι (Z.ofInt 0, some [N.ofNat 3])
        (.val (q0 4096)) ∧
      (PPtr.val (q0 4096)).addr? (mem1 (blk .stack)) = some 0 := by
  refine ⟨fun aid b base k _ hb hk => ?_, .alloc _ _ _ _ (by decide +kernel), by decide +kernel⟩
  simp only [Equiv.Whole.RelF6.Examples.μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
  split at hb
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hk; decide +kernel
  · cases hb

/-- **Mutation: `¬ ArgvAid` dropped.** At `argv`'s allocation `1` (Vellvm base `8`, LLVM2Lean
address `4096`), `AddrAgreeNoArgv` holds, yet the pointer related to `(0, some [1])` is at address
`4088`: LLVM2Lean's `free` there is not the null free. -/
theorem addr_argv_nonzero :
    ArgvAid (N.ofNat 1) ∧ AddrAgreeNoArgv (μAt 8).ι (mem1 (blk .stack)) ∧
      PtrRel (μAt 8).ι (Z.ofInt 0, some [N.ofNat 1]) (.val (q0 8)) ∧
      (PPtr.val (q0 8)).addr? (mem1 (blk .stack)) ≠ some 0 :=
  ⟨.inl rfl, Equiv.Whole.RelF6.Examples.addr_argv_ok.1, .alloc _ _ _ _ (by decide +kernel),
    by decide +kernel⟩

end Equiv.Whole.FreeZeroProvF6Examples
