import Equiv.Whole.UBFreeOracleIndepAFinal
import Equiv.Whole.PrefixLockClose

/-!
# Oracle independence (A): the payoff corollary, `equiv_F4` from UB-freedom at `Orc.zero`

`UBFreeF4.equiv_F4_of_ubfree_stmt`
(`UBFreeF4.lean`:372, proved by `PrefixLockClose.equiv_F4_of_ubfree`) takes `UBFreeL m file`:
LLVM2Lean's run of `main` ends in no UB at **every** `LibOk` oracle. (A)'s
`UBFreeOracleIndep.ubfreeL_of_zero_stmt` derives that from the one run at `Orc.zero`, given F4's
`Setting` and `NoWrapGep`. Composed, F4 equivalence follows from UB-freedom (and no `oom`) at the
zero oracle alone:

* `equiv_F4_of_ubfreeZ_stmt`: `equiv_F4_of_ubfree_stmt` with `UBFreeL m file` replaced by
  `NoWrapGep p`, `UBFreeZ m file` and `NoOomZ m file`. The other premises are unchanged and in the
  same order (the five conjuncts of `UBFreeF4.Setting`, unfolded as in `equiv_F4_of_ubfree_stmt`,
  then `Kept p`).
* `equiv_F4_of_ubfreeZ_of_A`: the statement from (A)'s statement `ubfreeL_of_zero_stmt`. Composition
  only: `ubfreeL_of_zero_stmt` at `Setting`, then `PrefixLockClose.equiv_F4_of_ubfree`.
* `equiv_F4_of_ubfreeZ_of_open`: the statement from the open named hypotheses of
  `UBFreeOracleIndepAFinal.ubfreeL_of_zero_of_open` (`GlobMemStep` and `FreeArgOff0Stmt`;
  `EnvAvoidReach` and `EnvArgsAvoidReach` via `UBFreeOracleIndepAEnvAvoidProof`), the same binders
  in the same order.

`UBFreeOracleIndepACorExamples`: a closed instance of every premise
(`fn_call_ptr_local.ll`), and the mutations for the replaced premise (`oracle_addr.ll`,
`nusw_wrap.ll`).

No new definition besides the statement. No `sorry`; standard axioms only.
LLVM2Lean 0.4.1 with FVM 0.6.0.
-/

namespace Equiv.Whole.UBFreeOracleIndepACor

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP)
open Equiv.Whole.UBFreeOracleIndep (UBFreeZ NoOomZ NoWrapGep ubfreeL_of_zero_stmt)

set_option autoImplicit false

/-- **`equiv_F4` from UB-freedom at the zero oracle**: `UBFreeF4.equiv_F4_of_ubfree_stmt` with
`UBFreeL m file` (no UB at every `LibOk` oracle) replaced by `NoWrapGep p` (no `getelementptr`
that reads an address), `UBFreeZ m file` (no UB at `Orc.zero`) and
`NoOomZ m file` (no `oom` at `Orc.zero`). -/
def equiv_F4_of_ubfreeZ_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → NoWrapGep p → UBFreeZ m file → NoOomZ m file →
    UBFreeF4.Kept p → E1ok ι p m file

/-- **The corollary from (A)'s statement**: (A) turns the zero-oracle premises into `UBFreeL`, and
`PrefixLockClose.equiv_F4_of_ubfree` (the proof of record of `equiv_F4_of_ubfree_stmt`) does the
rest. -/
theorem equiv_F4_of_ubfreeZ_of_A (hA : ubfreeL_of_zero_stmt) : equiv_F4_of_ubfreeZ_stmt :=
  fun ι p m file hp hs hc hf hav hw hz ho hk =>
    PrefixLockClose.equiv_F4_of_ubfree ι p m file hp hs hc hf hav
      (hA p m file ⟨hp, hs, hc, hf, hav⟩ hw hz ho) hk

/-- **The corollary at the (A) route's open hypotheses**: `equiv_F4_of_ubfreeZ_of_A` at
`UBFreeOracleIndepAFinal.ubfreeL_of_zero_of_open`, with its open named hypotheses as binders
(same names and order). -/
theorem equiv_F4_of_ubfreeZ_of_open (hGM : UBFreeOracleIndepAAux.GlobMemStep)
    (hF : UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt) : equiv_F4_of_ubfreeZ_stmt :=
  equiv_F4_of_ubfreeZ_of_A (UBFreeOracleIndepAFinal.ubfreeL_of_zero_of_open hGM hF)

end Equiv.Whole.UBFreeOracleIndepACor
