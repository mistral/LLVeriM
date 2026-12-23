import Equiv.Whole.ArgvStrAvoidStart
import Equiv.Whole.ArgvStrAvoidKeepExamples
import Equiv.Whole.MemPtrsEntryF6Examples

/-!
# Rule 6 for `ArgvStrAvoidStart`

**Instance** (`startAvAt_mainargs`): on `mainargs.ll` (in F6, `MemPtrsEntryF6Examples.inF6_mainargs`;
`CorrP`, `ExamplesRunF1.corrP_mainargs`), at the oracle `ArgvStrSimExamples.oM` (`oracleOf6`'s shape:
`argv`'s answers `argvLow`, `argvLow + 2^33`), `startAvAt` gives `StrAvAt mainargsM 3 x0M`: the
configuration `(.call c rootStack, sM)` that the set-up returns, at the string block
`sb = s1M.mem.blocks.size = 3`. All of `startAvAt`'s premises are discharged: `InF6`, `CorrP`,
`mainIdx = some 0`, `@main`'s type, and the two runs (kernel evaluation). This is `StartCase`'s
conclusion on a concrete argc program; `startCase` is `startAvAt` at `AvCtx`'s `StrCtx`.

What is not discharged here: `AvCtx` itself. Its `StrCtx` also needs `RunHypF6 mainargsP` at the
oracle `oracleOf6 mainargsP mainargsM "todo"`, and its reached clause needs `StrLockV`, `StrShape`
and `StrLow` at every `ReachL` configuration. `startAvAt` does not use them,
so the instance is stated through it, at `oM`.

**Mutations**
* `not_strAvAt_sb4`: at `sb = 4` (the array block taken as the string block), `StrAvAt` fails at the
  same configuration: `4 + 1 < 5` is false (`bound`).
* `not_strAvAt_sb2`: at `sb = 2` (`argvBlks 2 = [2, 3]`), F6 fails at the same configuration: the
  address table's code-block entry for `@main`'s entry label is block 2 (`addrs.blocks`). So `sb`
  must be `s1.mem.blocks.size`, as `startAvAt` states it, and not lower.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidStartExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrSimExamples (oM s1M size_s1M init_mainargs)
open Equiv.Whole.ArgvStrAvoidKeepExamples (setupM sM x0M ctOf setupM_eq size_sM)
open Equiv.Whole.ArgvStrEq

theorem mainIdx_mainargs : Equiv.Whole.mainIdx mainargsM = some 0 := by decide +kernel

theorem fn_mainargs : ∃ fn, mainargsM.funcs[0]? = some fn ∧
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (mainargsM.funcs[0]?.map (·.ty)) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by
    decide +kernel
  revert h
  cases mainargsM.funcs[0]? with
  | none => intro h; cases h
  | some fn => intro h; exact ⟨fn, rfl, Option.some.inj h⟩

theorem x0M_eq : ∃ l c, setupM = .ret l (.ok c, sM) ∧ x0M = (.call c rootStack, sM) := by
  obtain ⟨l, c, h⟩ := setupM_eq
  refine ⟨l, c, h, ?_⟩
  simp only [x0M, h, ctOf, Option.getD_some]

/-- **Instance**: `StartCase`'s conclusion on `mainargs.ll`'s set-up, at
`sb = s1M.mem.blocks.size = 3`, through `startAvAt` with every premise discharged. -/
theorem startAvAt_mainargs : StrAvAt mainargsM 3 x0M := by
  obtain ⟨l, c, h, hx⟩ := x0M_eq
  obtain ⟨fn, hfn, hty⟩ := fn_mainargs
  rw [hx, ← size_s1M]
  exact startAvAt inF6_mainargs corrP_mainargs mainIdx_mainargs hfn hty init_mainargs h

/-- **Mutation**: at `sb = 4`, the bound fails (`sM` has 5 blocks). -/
theorem not_strAvAt_sb4 : ¬ StrAvAt mainargsM 4 x0M := by
  intro h
  have hb := h.bound
  obtain ⟨l, c, -, hx⟩ := x0M_eq
  rw [hx] at hb
  rw [show (sM.mem.blocks.size) = 5 from size_sM] at hb
  exact absurd hb (by decide)

/-- **Mutation**: at `sb = 2`, F6 fails (`@main`'s entry code block is block 2). -/
theorem not_strAvAt_sb2 : ¬ StrAvAt mainargsM 2 x0M := by
  intro h
  have ha := h.addrs
  obtain ⟨l, c, -, hx⟩ := x0M_eq
  rw [hx] at ha
  change StrAddrs 2 sM.addrs at ha
  revert ha
  unfold StrAddrs argvBlks
  decide +kernel

end Equiv.Whole.ArgvStrAvoidStartExamples
