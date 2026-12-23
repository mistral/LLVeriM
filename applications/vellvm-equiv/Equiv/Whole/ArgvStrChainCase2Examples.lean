import Equiv.Whole.ArgvStrChainInstExamples
import Equiv.Whole.ArgvStrOracle6Examples
import Equiv.Whole.ArgvStrOracle6ExamplesPco
import Equiv.Whole.RunHypPcoF6Main
import Equiv.Whole.ArgvStrChainStartCall
import Equiv.Whole.EntryF6LRetCore
import Equiv.Whole.MemF6InitF6

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# A reached case-2 configuration of `ptr_callee_out.ll` at `oracleOf6`

Rule 6 for case 2 cites `chainStep2_pco_reached` (ArgvStrChainInstExamples)
as the applied instance, and requires its non-vacuity: a configuration of `ptr_callee_out.ll`'s
`"todo"` run **at `oracleOf6 p pcoM "todo"`** that is reached, steps on, and is in `ChainCase2`.
`pco_case_needed` exhibits one at the stand-in `oP`, whose `alloca` answers are not Vellvm's.

**The transfer.** `runCase_of_agree` moves a `runCaseB` witness of a closed-form run at any
concrete oracle `o` to any `o'` that agrees with `o` below the run's counter bound: the witness
configuration `y` is reached at `o'` (`reachL_of_agree`) and its step is the same at `o'`
(`machineT_agree`), since `stepLeB` bounds the counters of `y` and of the step's result. The bound
check is the only kernel work; `ChainCaseN` is a function of the configuration and the module.

**Case 2 at `pcoM`.** `pco_case2_of_agree` is the case-2 existence at `oracleOf6 p pcoM "todo"`
for any concrete `o` with three inputs: the case witness `hK` and the bound check `hle` (both
`decide +kernel` once `o` is concrete) and the agreement `hag` with `oracleOf6`. `oPR` / `pco_agree`
(`ArgvStrOracle6ExamplesPco`) are exactly `o` and `hag`; the swap is one line. `pco_case2_reached`
composes it with `chainStep2_pco_reached`: under the same `ChainSetting`, the reached case-2
configuration at `oracleOf6` exists and `ChainStep2` gives `ChainF6` after its step.

`pco_case2_checks_oP` runs the two kernel checks at `oP` (bound 10 internal, 0 environment), so the
check terms are known to evaluate on this program; they are checked at `oPR` with the swap.

**Closed**: `strCtx_pco` is `StrCtx pcoP pcoM 2` with no premise
(`RunHypF6 pcoP` is `runHypF6_pco`), so `pco_case2_reached_closed` exhibits the
`ChainSetting` (`chainSetting_of_strCtx`) and the reached case-2 configuration with `ChainF6` after
its step, with no hypothesis.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.ArgvStrChainCase2Examples

open Equiv.Whole (ReachL mainSetupG postSt)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq step?_of_eq trace)
open Equiv.Whole.ArgvStrChainExamples
open Equiv.Whole.ArgvStrChainInstExamples
open Equiv.Whole.ArgvStrEq.Oracle6Examples (ticksLeB bnd ticksLe_of stepLeB reachL_of_agree machineT_agree)
open Equiv.Whole.F6 (oracleOf6)

/-- **A case witness moves between agreeing oracles**: if the run at `o` (`fuel` steps) has a
configuration that steps on and is in case `k`, and every configuration of that run and its step's
result have counters within `bnd ni ne`, then at any `o'` agreeing with `o` below that bound the
same configuration is reached, steps on to the same configuration, and is in case `k` only. -/
theorem runCase_of_agree {m : Module} {f : FnId} {file : String} {o o' : Orc} {fuel k ni ne : Nat}
    (hK : runCaseB m f file o fuel k = true) (hk : k ≠ 0)
    (hle : (runG m f file o fuel).all (stepLeB m o ni ne) = true)
    (hag : ∀ kd n, n < bnd ni ne kd → o.get kd n = o'.get kd n) :
    ∃ y y' l, ReachL m f (argcArgsL file) o' y ∧ machineT {} m o' y = .ret l (.inl y') ∧
      ChainCaseN m k y ∧ ∀ k', ChainCaseN m k' y → k' = k := by
  unfold runCaseB at hK
  obtain ⟨y, hy, hb⟩ := List.any_eq_true.1 hK
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hs, hc⟩ := hb
  obtain ⟨⟨l, y'⟩, hs⟩ := Option.isSome_iff_exists.1 hs
  have hst : machineT {} m o y = .ret l (.inl y') := step?_eq hs
  have hr : ReachL m f (argcArgsL file) o y := by
    unfold runG at hy
    split at hy
    · rename_i x0 h0
      exact reachG_of_mem fuel x0 (reachG_start h0) y hy
    · cases hy
  have hb := List.all_eq_true.1 hle y hy
  simp only [stepLeB, Bool.and_eq_true] at hb
  obtain ⟨hy0, hy1⟩ := hb
  rw [hst] at hy1
  have hz0 := ticksLe_of hy0
  have hz1 := ticksLe_of hy1
  have hr' := reachL_of_agree hr fun kd n hn => hag kd n (Nat.lt_of_lt_of_le hn (hz0 kd))
  have hst' := machineT_agree hst fun kd n hn => hag kd n (Nat.lt_of_lt_of_le hn (hz1 kd))
  have h0 : caseB m y ≠ 0 := hc ▸ hk
  obtain ⟨hin, huniq⟩ := chainCase_unique h0
  exact ⟨y, y', l, hr', hst', hc ▸ hin, fun k' h' => (huniq k' h').trans hc⟩

/-- **Case-2 existence at `oracleOf6`**: from a concrete oracle `o` with the case-2
witness and the counter bound checked on `ptr_callee_out.ll`'s run at `o`, and `o` agreeing with
`oracleOf6 p pcoM "todo"` below the bound, a reached configuration of the run **at `oracleOf6`**
steps on and is in `ChainCase2` only. At `o := oPR`, `hag := pco_agree`. -/
theorem pco_case2_of_agree {p : Equiv.Fragment.Prog} {o : Orc} {ni ne : Nat}
    (hK : runCaseB pcoM 2 "todo" o 40 2 = true)
    (hle : (runG pcoM 2 "todo" o 40).all (stepLeB pcoM o ni ne) = true)
    (hag : ∀ kd n, n < bnd ni ne kd → o.get kd n = (oracleOf6 p pcoM "todo").get kd n) :
    ∃ y y' l, ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y ∧
      machineT {} pcoM (oracleOf6 p pcoM "todo") y = .ret l (.inl y') ∧
      ChainCase2 pcoM y ∧ ∀ k', ChainCaseN pcoM k' y → k' = 2 :=
  runCase_of_agree hK (by decide) hle hag

/-- **The applied case-2 instance at a reached configuration that exists**: under a
`ChainSetting` at `pcoM` and the pre-staged agreement inputs,
there is a reached case-2 configuration of `ptr_callee_out.ll` at `oracleOf6` whose step continues,
and `ChainStep2` gives `ChainF6` after it (`chainStep2_pco_reached`). -/
theorem pco_case2_reached
    {p : Equiv.Fragment.Prog} {o : Orc} {ni ne : Nat}
    (hK : runCaseB pcoM 2 "todo" o 40 2 = true)
    (hle : (runG pcoM 2 "todo" o 40).all (stepLeB pcoM o ni ne) = true)
    (hag : ∀ kd n, n < bnd ni ne kd → o.get kd n = (oracleOf6 p pcoM "todo").get kd n) :
    ∀ ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∃ y y' l', ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y ∧
        ChainCase2 pcoM y ∧ machineT {} pcoM (oracleOf6 p pcoM "todo") y = .ret l' (.inl y') ∧
        ChainF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") s1.mem.blocks.size y' := by
  intro ws F genv fn l s1 hSet
  obtain ⟨y, y', l', hy, hst, h2, -⟩ := pco_case2_of_agree hK hle hag
  exact ⟨y, y', l', hy, h2, hst,
    chainStep2_pco_reached p ws F genv fn l s1 hSet y y' l' hy h2 hst⟩

/-- **The two copies of `pcoM` are one module** (both `ll_file%` of
`docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll`): the agreement is stated at
`ArgvStrChainCallerExamples.pcoM`, this file at `ArgvStrChainExamples.pcoM`. -/
theorem pcoM_eq_caller : pcoM = ArgvStrChainCallerExamples.pcoM := rfl

/-- **The two kernel checks evaluate on this program** (at the stand-in `oP`; re-run at `oPR` with
the swap): the case-2 witness, and every configuration of the 40-step run and its step's result
within 10 internal counters (`argv` at 6/7, the `alloca`s at 8/9) and no environment counter. -/
theorem pco_case2_checks_oP :
    runCaseB pcoM 2 "todo" oP 40 2 = true ∧
      (runG pcoM 2 "todo" oP 40).all (stepLeB pcoM oP 10 0) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The bound is tight** (mutation): at 9 internal counters the bound check fails, so `hag` has
to cover the second `alloca`'s answer at counter 9. -/
theorem pco_bound_tight : (runG pcoM 2 "todo" oP 40).all (stepLeB pcoM oP 9 0) = false := by
  decide +kernel

/-! ## The swap: `o := oPR`, `hag := pco_agree` -/

open Equiv.Whole.ArgvStrEq.Oracle6Examples (oPR pco_agree pcoP)

/-- **The case sequence at `oPR` is the one at `oP`**: `oPR`'s
answers (the function addresses 24/32/40, `argv`, the `alloca`s at 48/56) move pointer values only,
so the 40-step run has the same 19 configurations in the same cases. -/
theorem pco_cases_oPR : (runG pcoM 2 "todo" oPR 40).map (caseB pcoM) =
    [4, 2, 2, 2, 4, 4, 2, 3, 5, 4, 4, 2, 2, 3, 5, 3, 6, 6, 0] := by
  decide +kernel

/-- The two kernel checks of `pco_case2_of_agree` at `oPR` (bound 10 internal, 0 environment). -/
theorem pco_case2_checks_oPR :
    runCaseB pcoM 2 "todo" oPR 40 2 = true ∧
      (runG pcoM 2 "todo" oPR 40).all (stepLeB pcoM oPR 10 0) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **Case-2 existence at the real `oracleOf6`**: a configuration of `ptr_callee_out.ll`'s
`"todo"` run at `oracleOf6 pcoP pcoM "todo"` is reached, steps on, and is in `ChainCase2` only.
`pco_case2_of_agree` at `o := oPR`, `hag := pco_agree`
(`pcoM_eq_caller`: both `pcoM`s are the same `ll_file%`). -/
theorem pco_case2_oracleOf6 :
    ∃ y y' l, ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") y ∧
      machineT {} pcoM (oracleOf6 pcoP pcoM "todo") y = .ret l (.inl y') ∧
      ChainCase2 pcoM y ∧ ∀ k', ChainCaseN pcoM k' y → k' = 2 :=
  pco_case2_of_agree pco_case2_checks_oPR.1 pco_case2_checks_oPR.2 (pcoM_eq_caller ▸ pco_agree)

/-- **The applied case-2 instance at `oracleOf6`, with the configuration exhibited**:
`pco_case2_reached` at `o := oPR`, `hag := pco_agree`, `p := pcoP`. Its one remaining premise is
a `ChainSetting` at `pcoP`/`pcoM`. -/
theorem pco_case2_reached_oracleOf6 :
    ∀ ws F genv fn l s1, ChainSetting pcoP ws pcoM F genv 2 fn l s1 →
      ∃ y y' l', ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") y ∧
        ChainCase2 pcoM y ∧ machineT {} pcoM (oracleOf6 pcoP pcoM "todo") y = .ret l' (.inl y') ∧
        ChainF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") s1.mem.blocks.size y' :=
  pco_case2_reached pco_case2_checks_oPR.1 pco_case2_checks_oPR.2
    (pcoM_eq_caller ▸ pco_agree)

/-! ## The `ChainSetting` at `pcoP` (`runHypF6_pco`) -/

/-- `RunHypPcoF6.pcoP` is this file's `pcoP` (both `vellvm_ast%` of
`docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast`). -/
theorem pcoP_eq_runHyp : pcoP = Equiv.Whole.RunHypPcoF6.pcoP := rfl

/-- `RunHypF6 pcoP` with no premise: `runHypF6_pco`. -/
theorem runHypF6_pcoP : Equiv.Whole.F6.RunHypF6 pcoP :=
  pcoP_eq_runHyp ▸ Equiv.Whole.RunHypPcoF6.runHypF6_pco

/-- `@main` is function 2 of `pcoM`. -/
theorem mainIdx_pcoM : Equiv.Whole.mainIdx pcoM = some 2 := by decide +kernel

/-- `@main` has type `i32 (i32, ptr)`. -/
theorem fn_pcoM : ∃ fn, pcoM.funcs[2]? = some fn ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (pcoM.funcs[2]?.map (·.ty)) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by
    decide +kernel
  revert h
  cases pcoM.funcs[2]? with
  | none => intro h; cases h
  | some fn => intro h; exact ⟨fn, rfl, Option.some.inj h⟩

/-- **`StrCtx` at `ptr_callee_out.ll`**, with no premise: `inF6_pco`, `corrP_pco`,
`runHypF6_pcoP`, and `initModule` returning (`mainSetupL_ret6`, then `mainSetupL_split`;
`pcoM` has no global). -/
theorem strCtx_pco : ∃ fn s1, StrCtx pcoP pcoM 2 fn [] s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_pcoM
  obtain ⟨pl, s, hrun⟩ := Equiv.Whole.EntryF6LRetCore.mainSetupL_ret6
    Equiv.Whole.ArgvStrEq.Oracle6Examples.inF6_pco
    (pcoM_eq_caller ▸ Equiv.Whole.ArgvStrEq.Oracle6Examples.corrP_pco) 2 "todo"
    (by decide +kernel) (by decide +kernel) (oracleOf6 pcoP pcoM "todo")
  obtain ⟨s1, hi, -⟩ := Equiv.Whole.MemF6InitF6.mainSetupL_split hrun
  exact ⟨fn, s1, Equiv.Whole.ArgvStrEq.Oracle6Examples.inF6_pco,
    pcoM_eq_caller ▸ Equiv.Whole.ArgvStrEq.Oracle6Examples.corrP_pco, runHypF6_pcoP,
    mainIdx_pcoM, hf, hty, hi⟩

/-- **The case-2 instance at `oracleOf6`, closed**: `pco_case2_reached_oracleOf6` at the
`ChainSetting` that `chainSetting_of_strCtx` gives from `strCtx_pco`. No premise. -/
theorem pco_case2_reached_closed :
    ∃ ws F genv fn s1, ChainSetting pcoP ws pcoM F genv 2 fn [] s1 ∧
      ∃ y y' l', ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") y ∧
        ChainCase2 pcoM y ∧ machineT {} pcoM (oracleOf6 pcoP pcoM "todo") y = .ret l' (.inl y') ∧
        ChainF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") s1.mem.blocks.size y' := by
  obtain ⟨fn, s1, hS⟩ := strCtx_pco
  obtain ⟨ws, hcw⟩ := hS.2.1.1
  obtain ⟨F, genv, hSet⟩ := chainSetting_of_strCtx hS hcw
  exact ⟨ws, F, genv, fn, s1, hSet, pco_case2_reached_oracleOf6 ws F genv fn [] s1 hSet⟩

end Equiv.Whole.ArgvStrChainCase2Examples
