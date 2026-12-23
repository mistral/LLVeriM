import Equiv.Whole.AALinksF0Free
import Equiv.Whole.RelF6ReadersAALiftExamples
import Equiv.Whole.FreeClassAAExamples
import Equiv.Whole.GlueF6FullExamples

/-!
# Rule 6 for `AALinksF0Free`

* Instances: `freeZeroOk_R_ret1`, the generic lemma at the **non-empty** `R := fun _ => True` on
  `ret1.ll` (through `freeLinkHead_ret1` and `noRelocObs_ret1`), and `hZR_F0_ret1`, the `AALeaves`
  term on `ret1.ll` from `inF6_ret1` and `runHypF6AA_ret1` only. Both are vacuous at the `free`
  head: no `free` is reached on `ret1.ll`. `witness_ret.ll`'s frees would be vacuous too, since
  `FreeZeroOk` reads only zero-address frees and Vellvm never allocates at 0
  (`freeZeroOk_of_mallocBase`). The reached zero-address `free` is in
  `AALinksF0FreeReached` (`zw_free0_reached_F0`, `zw_free0_hZR_F0`, mutation
  `zw_free0_not_freeZeroOk`, on `zw_gep_malloc.ll`);
* Mutation (the link dropped): `mut_link_dropped`, `FreeClassAAExamples.reloc_zero_nonzero`. An id
  in `R` named by a `(0, some [aid])` pointer, with no `RelocAid` behind it, is relocated to a
  non-zero LLVM2Lean address while every address relation holds: the `free` is not the null free,
  so `¬ R aid` (the conclusion the link buys through `notReloc_free0_run`) is what the arm needs.
-/

set_option autoImplicit false

namespace Equiv.Whole.AALinksF0FreeExamples

open Equiv.Whole.RunHypF3 (VPos FTab)

/-- **Instance**: `freeZeroOk_R` at the non-empty `R := fun _ => True` on `ret1.ll`. -/
theorem freeZeroOk_R_ret1 (F : FTab) (Bx : VPos → Prop) :
    Equiv.Whole.FreeSiteF6.FreeZeroOk Equiv.Whole.ExamplesRunF1.ret1P F (fun _ => True) Bx :=
  Equiv.Whole.AALinksF0Free.freeZeroOk_R Equiv.Whole.F6FullAAExamples.noRelocObs_ret1
    (Equiv.Whole.RelF6.ReadersAALiftExamples.freeLinkHead_ret1 F)

/-- **Instance**: `AALeaves`' `hZR` term on `ret1.ll`, with no premise. -/
theorem hZR_F0_ret1 :
    Equiv.Whole.FreeSiteF6.FreeZeroOk Equiv.Whole.ExamplesRunF1.ret1P
      (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.ExamplesRunF1.ret1P)
      (Equiv.Whole.RelocTestAA.relocR Equiv.Whole.ExamplesRunF1.ret1P
        (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.ExamplesRunF1.ret1P))
      (Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower Equiv.Whole.ExamplesRunF1.ret1P)
        (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.ExamplesRunF1.ret1P)) :=
  Equiv.Whole.AALinksF0Free.hZR_F0_bad Equiv.Whole.GlueF6FullExamples.inF6_ret1
    Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1

/-- **Mutation: the link dropped.** Allocation `3` in `R` with no `RelocAid` behind it: the address
relations `AddrAgreeExcept (ArgvAid ∨ R)` and `RelocAgree R 4088` hold, yet the pointer related to
`(0, some [3])` is at LLVM2Lean address `4088`, not the null free. `FreeZeroOk` at `R` is what
excludes this, and `freeZeroOk_R` gets it only through the link. -/
theorem mut_link_dropped :
    Equiv.Whole.RelF6.AddrAgreeExcept (fun a => Equiv.Whole.RelF6.ArgvAid a ∨ a = N.ofNat 3)
        (Equiv.Whole.RelF6.Examples.μ3At 8).ι
        (Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk .stack)) ∧
      Equiv.Whole.RelF6.RelocAgree (fun a => a = N.ofNat 3) 4088
        (Equiv.Whole.RelF6.Examples.μ3At 8).ι
        (Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk .stack)) ∧
      Equiv.Bridge.PtrRel (Equiv.Whole.RelF6.Examples.μ3At 8).ι (Z.ofInt 0, some [N.ofNat 3])
        (.val (Equiv.Whole.FreeZeroProvF6Examples.q0 8)) ∧
      (LLVM2Lean.IR.PPtr.val (Equiv.Whole.FreeZeroProvF6Examples.q0 8)).addr?
        (Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk .stack)) ≠ some 0 :=
  Equiv.Whole.FreeClassAAExamples.reloc_zero_nonzero

end Equiv.Whole.AALinksF0FreeExamples
