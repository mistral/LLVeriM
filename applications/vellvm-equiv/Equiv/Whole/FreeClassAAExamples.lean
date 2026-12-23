import Equiv.Whole.OtherIntrWildF6
import Equiv.Whole.FreeZeroProvF6Examples

/-!
# Rule-6 checks for the `free` class at `{Ad E New}[AdCarry]{Bx}`

`OtherIntrF6.freeHeadArm6RqAd` / `OtherIntrWildF6.freeHeadArm6WRqAd` prove the `free` arm
`FreeHeadArm6 … (Rq := Rq) (Ad := Ad) (Bx := Bx)` at any agreement `Ad` with an `AdCarry Ad E New`
instance. They need `hBx`, which says `Bx` excuses only `Bad6` heads at non-`malloc` heads, and
`hZ : FreeSiteF6.FreeZeroOk p F E Bx`, which says a reached `free` of a local `(0, some [aid])` has
`aid ∉ E`.

* **Instance (AA):** at `AdAA R K` (`RelF6.adCarry_AA R K`, exemption `ArgvAid ∨ R`), the arm
  elaborates from `FreeZeroOk p F (ArgvAid ∨ R) Bx`, at both `wild` values. That `FreeZeroOk` is
  `freeZeroOk_AA`.
* **Instance (default):** `freeHeadArm6Rq`/`WRq` are the arm at `AddrAgreeNoArgv`/`Bad6`.
  `FreeArm6` and `FreeHeadArm6` at the defaults are their old texts (`rfl`).
* **Mutation (`¬ E aid` is needed at `AdAA`):** let allocation `3` be relocated
  (`R := (· = 3)`), at Vellvm base `8` and LLVM2Lean address `4096`, so `K = 4088`. Then
  `AddrAgreeExcept (ArgvAid ∨ R)` and `RelocAgree R 4088` both hold. Yet the pointer
  `PtrRel`-related to `(0, some [3])` is at address `4088`, not `0`, so LLVM2Lean's `free` is not
  the null free. `addr?_zeroAd` therefore cannot drop `¬ E aid`, and `FreeZeroOk`'s `R` half is
  real content: at `E = ArgvAid` alone (`freeZeroOk_of_sealed`) a relocated zero-address operand
  is not excluded. The reached form of this shape (a relocated `malloc` pointer freed at an
  address that is not its logged base, `BadAddrObsFree`) is
  `AARelocSinkF6.free0_q_reach_addrObs`. `RegionsR` is left out here: a
  region-respecting state needs addresses at or above `argvLow + 2^34`, and the read does not use
  it.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.FreeClassAAExamples

open Equiv.Whole
open Equiv.Bridge Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6 (ArgvAid AddrAgreeExcept RelocAgree AdAA)
open LLVM2Lean.IR (PPtr Ptr)

set_option autoImplicit false

/-- **Instance (AA), `wild := false`**: the `free` arm at `AdAA R K` from `FreeZeroOk` at
`ArgvAid ∨ R`. -/
example (p ws m F genv o) {Rq : RunHypF3.VPos → List F6.Req6} (R : N → Prop) (K : Int)
    {Bx : RunHypF3.VPos → Prop} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : F6.RunHypF6X Adm p) (hRqS : F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x →
      ¬ GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a) Bx) :
    OtherIntrF6.FreeHeadArm6 p ws m F genv o (Rq := Rq) (Ad := AdAA R K) (Bx := Bx) :=
  haveI := RelF6.adCarry_AA R K
  OtherIntrF6.freeHeadArm6RqAd p ws m F genv o hc hC hp hrun hRqS hBx hZ

/-- **Instance (AA), `wild := true`.** -/
example (p ws m F genv o) {Rq : RunHypF3.VPos → List F6.Req6} (R : N → Prop) (K : Int)
    {Bx : RunHypF3.VPos → Prop} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : F6.RunHypF6X Adm p) (hRqS : F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x →
      ¬ GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a) Bx) :
    OtherIntrF6.FreeHeadArm6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R K) (Bx := Bx) :=
  haveI := RelF6.adCarry_AA R K
  OtherIntrWildF6.freeHeadArm6WRqAd p ws m F genv o hc hC hp hrun hRqS hBx hZ

/-- `FreeArm6` at the default `Ad`/`Bx` is its `AddrAgreeNoArgv`/`Bad6` text. -/
example (p ws m F genv o A) (wild : Bool) :
    FreeSiteF6.FreeArm6 p ws m F genv o A wild =
      FreeSiteF6.FreeArm6 p ws m F genv o A wild F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- `FreeHeadArm6` at the default `Ad`/`Bx` is its `AddrAgreeNoArgv`/`Bad6` text. -/
example (p ws m F genv o) (wild : Bool) :
    OtherIntrF6.FreeHeadArm6 p ws m F genv o wild =
      OtherIntrF6.FreeHeadArm6 p ws m F genv o wild F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- **Mutation: `¬ E aid` dropped at the AA exemption.** Allocation `3` is relocated
(`R := (· = 3)`, `K = 4088`): it sits at Vellvm base `8` and LLVM2Lean address `4096`. Both
`AddrAgreeExcept (ArgvAid ∨ R)` and `RelocAgree R 4088` hold, yet the pointer related to
`(0, some [3])` is at address `4088`: not the null free. -/
theorem reloc_zero_nonzero :
    AddrAgreeExcept (fun a => ArgvAid a ∨ a = N.ofNat 3)
        (Equiv.Whole.RelF6.Examples.μ3At 8).ι (mem1 (blk .stack)) ∧
      RelocAgree (fun a => a = N.ofNat 3) 4088
        (Equiv.Whole.RelF6.Examples.μ3At 8).ι (mem1 (blk .stack)) ∧
      PtrRel (Equiv.Whole.RelF6.Examples.μ3At 8).ι (Z.ofInt 0, some [N.ofNat 3])
        (.val (FreeZeroProvF6Examples.q0 8)) ∧
      (PPtr.val (FreeZeroProvF6Examples.q0 8)).addr? (mem1 (blk .stack)) ≠ some 0 := by
  refine ⟨fun aid b base k hA hb hk => ?_, fun aid b base k hr hb hk => ?_,
    .alloc _ _ _ _ (by decide +kernel), by decide +kernel⟩
  · simp only [Equiv.Whole.RelF6.Examples.μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · rename_i he
      exact absurd (Or.inr (by simp at he; exact he.symm)) hA
    · cases hb
  · subst hr
    simp only [Equiv.Whole.RelF6.Examples.μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      cases hk; decide +kernel
    · cases hb

end Equiv.Whole.FreeClassAAExamples
