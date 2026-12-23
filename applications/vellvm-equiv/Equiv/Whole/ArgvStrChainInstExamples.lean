import Equiv.Whole.ArgvStrChainExamples
import Equiv.Whole.ArgvStrChainStart
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.ArgvStrChainTerm
import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrChainRet
import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.ArgvStrChainCover
import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.ArgvStrChainStartCall
import Equiv.Whole.ArgvStrChainExt
import Equiv.Whole.ArgvStrChainPinDeclCompose
import Equiv.Whole.ArgvStrChainPinDeclFreePin
import Equiv.Whole.ArgvStrChainRetDeclTail

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# `ChainF6` instances at `mainargs.ll` and `ptr_callee_out.ll`

**The instance.** `chainF6_reached` is `ChainF6` at **every** `ReachL` configuration of a
program's `"todo"` run at `oracleOf6 p m "todo"`, in any `ChainSetting`, from the cases proved,
with no named `Prop` left as a hypothesis. Case 6 is premise-free
`chainStep6 := chainStep6_of_free freeRunPin` (ArgvStrChainPinDeclFreePin; `RetF6OfCallDecl`
is `retF6OfCallDecl_of_free freeRunPin` there).

Case 5 is `chainStep5_of_retResume` at the premise-free `ChainRet.retResumeF6`
(ArgvStrChainRetDeclTail, `retResumeF6_of_arms retResumeFn retResumeDecl`).

Case 1 is premise-free `chainStart` (ArgvStrChainStartCall) and case 4 is
premise-free `chainStep4 := chainStep4_of extSuspend4` (ArgvStrChainExt).
`AccessFreeStmt` is `accessFree_stmt`.

Cases 2 and 3 are `chainStep2_of_stackMove` and `chainStep3_of_stackMove` (`retPin3` folded in),
`StackMove` is `stackMove_todo` and coverage is `chainCases_cover`, all proved. There is no
per-program restatement: `chainF6_pco` and `chainF6_mainargs` are its applications.

`chainF6_pco` (function 2 of `pcoM`) and `chainF6_mainargs` (function 0 of `mainargsM`) are the
specialisations. `chainF6_pco_cut` pairs `chainF6_pco` with `pco_facts`, the kernel-checked cut of
the same run at the stand-in oracle `oP`: every case wrapper the instance uses (2 to 6) is taken at
a reached step of this program (`pco_cases`).

**Census (every case needed; not a premise mutation).** `pco_case_needed`: for each `k`
in 2 to 6, `ptr_callee_out.ll`'s run (at `oP`) has a reached configuration that steps on and is in
case `k` and in no other case. So dropping any one of the case arguments 2 to 6 of
`chainStmt_of_cases` (or any case from `ChainCover`'s K-set) leaves a reached
step of this program uncovered, and the instance's proof fails there. `pco_not_cover_no5` states
the case-5 instance (the returns from `@put`/`@get` into `@main`) in the form of
`ArgvStrChainCoverExamples.mf0_not_cover_no4`/`_no6`.

**The reached cover**. `chainCover_reached`:
every continuing step from a reached configuration of any program's
`"todo"` run at `oracleOf6` is in exactly one `ChainCaseN k`, `k` in 2 to 6: `chainF6_reached`
supplies `chainCases_cover`'s `ChainF6` premise and `chainCase_unique` the uniqueness.
`pco_cover_reached` is its `ptr_callee_out.ll` form.

**The reached return clause**.
`retF6_of_chainTerm`: at a `ChainF6` configuration at a function frame's terminator, a step to
`.ret r st'` gives `RetF6 … lk r` through `retPin3`, with `RetF6At` from `atTermF6At_step_ret`
(`atTermF6At_retW` at the reached `AtTermF6At`) and `LinkSeg lk` from the frame. `retF6_pco_reached`
is that at every such reached configuration of `ptr_callee_out.ll` at `oracleOf6`; `pco_rets` lists
them at `oP` (`@put`, `@get` into `@main`, `@main` into the start frame) and `pco_ret_from` shows
every other step into a `.ret` is the start frame's exit, to `.ret r []`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.ArgvStrChainInstExamples

open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq step?_of_eq trace)
open Equiv.Whole.ArgvStrChainExamples
open Equiv.Whole.F6 (oracleOf6)

/-! ## The instance -/

/-- **`ChainStmt`**: `ChainF6` at every reached configuration of any `m`'s function `f`, from the
proved cases 1 to 6, coverage and `accessFree_stmt`; no named `Prop` remains. -/
theorem chainF6_reached : ChainStmt :=
  chainStmt_of_cases chainStart (chainStep2_of_stackMove stackMove_todo)
    (chainStep3_of_stackMove stackMove_todo) chainStep4
    (ChainRet.chainStep5_of_retResume ChainRet.retResumeF6 stackMove_todo) chainStep6 chainCases_cover accessFree_stmt

/-- **(G) at `ptr_callee_out.ll`** (`@main` is function 2). -/
theorem chainF6_pco :
    ∀ p ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∀ y, ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y →
        ChainF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") s1.mem.blocks.size y :=
  fun p ws F genv fn l s1 => chainF6_reached p ws pcoM F genv 2 fn l s1

open Equiv.Whole.ExamplesRunF1 (mainargsM)

/-- **At `mainargs.ll`** (`@main` is function 0): the same instance. Its run takes no case 2, 4
(after the start) or 5 step (`mainargs_cases`). -/
theorem chainF6_mainargs :
    ∀ p ws F genv fn l s1, ChainSetting p ws mainargsM F genv 0 fn l s1 →
      ∀ y, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 p mainargsM "todo") y →
        ChainF6 p ws mainargsM F genv (oracleOf6 p mainargsM "todo") s1.mem.blocks.size y :=
  fun p ws F genv fn l s1 => chainF6_reached p ws mainargsM F genv 0 fn l s1

/-- **(G) paired with the cut**: the instance at `oracleOf6`, and at the stand-in `oP` every reached
configuration has `accessFree`, the skeleton, and each continuing step in exactly one case. -/
theorem chainF6_pco_cut :
    (∀ p ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∀ y, ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y →
        ChainF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") s1.mem.blocks.size y) ∧
    (∀ y, ReachL pcoM 2 (argcArgsL "todo") oP y → ChainLFacts pcoM oP y) :=
  ⟨chainF6_pco, pco_facts⟩

/-! ## The census: every case is needed at `ptr_callee_out.ll` -/

/-- Some configuration of the run steps on and is in case `k`. -/
def runCaseB (m : Module) (f : FnId) (file : String) (o : Orc) (fuel k : Nat) : Bool :=
  (runG m f file o fuel).any fun y => (step? m o y).isSome && caseB m y == k

theorem of_runCaseB {m : Module} {f : FnId} {file : String} {o : Orc} {fuel k : Nat}
    (h : runCaseB m f file o fuel k = true) (hk : k ≠ 0) :
    ∃ y y' l, ReachL m f (argcArgsL file) o y ∧ machineT {} m o y = .ret l (.inl y') ∧
      ChainCaseN m k y ∧ ∀ k', ChainCaseN m k' y → k' = k := by
  unfold runCaseB at h
  obtain ⟨y, hy, hb⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hs, hc⟩ := hb
  obtain ⟨⟨l, y'⟩, hs⟩ := Option.isSome_iff_exists.1 hs
  have hr : ReachL m f (argcArgsL file) o y := by
    unfold runG at hy
    split at hy
    · rename_i x0 h0
      exact reachG_of_mem fuel x0 (reachG_start h0) y hy
    · cases hy
  have h0 : caseB m y ≠ 0 := hc ▸ hk
  obtain ⟨hin, huniq⟩ := chainCase_unique h0
  exact ⟨y, y', l, hr, step?_eq hs, hc ▸ hin, fun k' h' => (huniq k' h').trans hc⟩

/-- **Each case 2 to 6 is needed**: `ptr_callee_out.ll`'s run has, for every `k` in 2 to 6, a
reached configuration that steps on and is in case `k` only. -/
theorem pco_case_needed : ∀ k, 2 ≤ k → k ≤ 6 →
    ∃ y y' l, ReachL pcoM 2 (argcArgsL "todo") oP y ∧ machineT {} pcoM oP y = .ret l (.inl y') ∧
      ChainCaseN pcoM k y ∧ ∀ k', ChainCaseN pcoM k' y → k' = k := by
  intro k h2 h6
  have hk : k ≠ 0 := by omega
  have hb : runCaseB pcoM 2 "todo" oP 40 k = true := by
    obtain rfl | rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals decide +kernel
  exact of_runCaseB hb hk

/-- **A cut without case 5 does not cover `ptr_callee_out.ll`**: a return into `@main` is reached,
steps on, and is in none of the cases 2, 3, 4 and 6. -/
theorem pco_not_cover_no5 : ∃ y y' l, ReachL pcoM 2 (argcArgsL "todo") oP y ∧
    machineT {} pcoM oP y = .ret l (.inl y') ∧ ChainCase5 y ∧
    ¬ (ChainCase2 pcoM y ∨ ChainCase3 pcoM y ∨ ChainCase4 pcoM y ∨ ChainCase6 y) := by
  obtain ⟨y, y', l, hr, hs, h5, hu⟩ := pco_case_needed 5 (by decide) (by decide)
  refine ⟨y, y', l, hr, hs, h5, fun h => ?_⟩
  rcases h with h | h | h | h
  · exact absurd (hu 2 h) (by decide)
  · exact absurd (hu 3 h) (by decide)
  · exact absurd (hu 4 h) (by decide)
  · exact absurd (hu 6 h) (by decide)

/-! ## The reached cover: `chainCases_cover` at real `ChainF6` configurations -/

/-- **Exactly one case at every reached continuing step** (any program):
`chainF6_reached` discharges `chainCases_cover`'s `ChainF6` premise at every `ReachL`
configuration of the `"todo"` run at `oracleOf6`, so the step is in some `ChainCaseN k` with `k` in
2 to 6, and `chainCase_unique` makes `k` the only one. -/
theorem chainCover_reached :
    ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
      ∀ (y y' : MCfg) (l' : List Event), ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y →
        machineT {} m (oracleOf6 p m "todo") y = .ret l' (.inl y') →
        ∃ k, 2 ≤ k ∧ k ≤ 6 ∧ ChainCaseN m k y ∧ ∀ k', ChainCaseN m k' y → k' = k := by
  intro p ws m F genv f fn l s1 hSet y y' l' hy hst
  have hC := chainCases_cover p ws m F genv f fn l s1 hSet y y' l' hy
    (chainF6_reached p ws m F genv f fn l s1 hSet y hy) hst
  have key : ∀ k, 2 ≤ k → k ≤ 6 → ChainCaseN m k y →
      ∃ k, 2 ≤ k ∧ k ≤ 6 ∧ ChainCaseN m k y ∧ ∀ k', ChainCaseN m k' y → k' = k := by
    intro k h2 h6 hk
    obtain ⟨-, hb⟩ := (chainCaseN_iff m k y).1 hk
    refine ⟨k, h2, h6, hk, fun k' hk' => ?_⟩
    exact ((chainCaseN_iff m k' y).1 hk').2.symm.trans hb
  rcases hC with h | h | h | h | h
  · exact key 2 (by decide) (by decide) h
  · exact key 3 (by decide) (by decide) h
  · exact key 4 (by decide) (by decide) h
  · exact key 5 (by decide) (by decide) h
  · exact key 6 (by decide) (by decide) h

/-- **The reached cover at `ptr_callee_out.ll`**:
every reached step of `@main`'s `"todo"` run at `oracleOf6` that continues lies in exactly one of
the cases 2 to 6, at a real `ChainF6` configuration (`chainF6_pco`).
`pco_case_needed` shows each of the five cases is the one taken at some reached step (at `oP`). -/
theorem pco_cover_reached :
    ∀ p ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∀ (y y' : MCfg) (l' : List Event),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y →
        machineT {} pcoM (oracleOf6 p pcoM "todo") y = .ret l' (.inl y') →
        ∃ k, 2 ≤ k ∧ k ≤ 6 ∧ ChainCaseN pcoM k y ∧ ∀ k', ChainCaseN pcoM k' y → k' = k :=
  fun p ws F genv fn l s1 => chainCover_reached p ws pcoM F genv 2 fn l s1

/-- **Case 2 applied at a reached configuration** (case-2 rule 6): at a reached
configuration of `ptr_callee_out.ll`'s `"todo"` run at `oracleOf6` in `ChainCase2` whose step
continues, `ChainStep2` (`chainStep2_of_stackMove stackMove_todo`) gives `ChainF6` at the next
configuration. Its inputs: `ChainF6 y` from `chainF6_pco`, `accessFree` from `accessFree_stmt` (the
setting's `StrCtx`), and the case. -/
theorem chainStep2_pco_reached :
    ∀ p ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∀ (y y' : MCfg) (l' : List Event),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") y → ChainCase2 pcoM y →
        machineT {} pcoM (oracleOf6 p pcoM "todo") y = .ret l' (.inl y') →
        ChainF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") s1.mem.blocks.size y' :=
  fun p ws F genv fn l s1 hSet y y' l' hy hK hst =>
    chainStep2_of_stackMove stackMove_todo p ws pcoM F genv 2 fn l s1 hSet y y' l' hy
      (chainF6_pco p ws F genv fn l s1 hSet y hy)
      (accessFree_stmt p pcoM 2 fn l s1 hSet.1 y hy) hK hst

/-! ## The reached return clause (`retPin3`) at `ptr_callee_out.ll`'s returning frames -/

open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The return clause at a returning frame, through `retPin3`**: at a configuration in `ChainF6` at
a function frame past its block's instructions (`headInst m fr = none`), a continuing step to
`.ret r st'` keeps the frames below (`st' = st`) and makes `RetF6 … lk r` at the same `μ`, `x` and
link `lk`, with the stack's `StackF6` unchanged. `RetF6At` is `atTermF6At_step_ret`'s (from
`atTermF6At_retW` at the reached `AtTermF6At` of `atTermF6At_of_frame`), and `RetF6` is
`retPin3 … hLk hH hS hRx hRA hrun`, with `hLk` the frame's own `LinkSeg lk cv cl` (`trivial` at
`.base`, the `cv.s0`/`cl.s0`/`dt` triple at `.fn`). -/
theorem retF6_of_chainTerm {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {sb : BlockId} {fr : FnFrame} {st : List CallFrame} {s : St} {y' : MCfg} {l' : List Event}
    {r : Ret} {st' : List CallFrame}
    (hCh : ChainF6 p ws m F genv o sb (.exec (.fn fr) st, s)) (hT : headInst m fr = none)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l' (.inl y'))
    (hy' : y'.1 = .ret r st') :
    st' = st ∧ ∃ (μ : MemMap) (x : VPos) (lk : Link), ChainCtx p ws m μ sb ∧
      RetF6 p ws m F genv o μ x lk r y'.2 ∧ StackF6 p ws m F genv o μ x lk st := by
  obtain ⟨μ, x, lk, hCtx, hFr, hSt⟩ := hCh
  obtain ⟨cv, cl, isp, hLk, hfn, hlen, hS, d, w, hH, -, -, -, hM, hos, hRx⟩ := hFr
  obtain ⟨hC, hp, -⟩ := id hCtx
  obtain ⟨hpc, hA⟩ := atTermF6At_of_frame hH hS hfn hlen hM hos hT
  rcases atTermF6At_run_of_machineT hH hA hfn.symm rfl rfl hpc hstep with
    ⟨lb', ρ', hx1, -⟩ | ⟨r', hx1, hL⟩
  · rw [hy'] at hx1; cases hx1
  · rw [hy'] at hx1
    cases hx1
    have hRA := atTermF6At_step_ret hC hp hH hRx hA hL
    have hrun : ∀ X, cl.run X = .ret [] (.ok (.inr r), y'.2) := by
      obtain ⟨v, w', st'', s'', μ', -, -, -, hrun, -⟩ := hRA
      intro X
      have h := (hL X).symm.trans (hrun X)
      injection h with h1 h2
      subst h1
      exact hL X
    exact ⟨rfl, μ, x, lk, hCtx, retPin3 p m o ws F genv μ x lk w d cv cl r y'.2 hLk hH hS hRx hRA hrun,
      hSt⟩

/-- **The reached `retPin3` instance at `ptr_callee_out.ll`**: at every reached terminator
configuration of `@main`'s `"todo"` run at `oracleOf6` whose step returns (`@put`, `@get` into
`@main`, and `@main` into the start frame; `pco_rets`), `RetF6` holds through `retPin3` at the
returned configuration (`chainF6_pco`). -/
theorem retF6_pco_reached :
    ∀ p ws F genv fn l s1, ChainSetting p ws pcoM F genv 2 fn l s1 →
      ∀ (fr : FnFrame) (st : List CallFrame) (s : St) (y' : MCfg) (l' : List Event) (r : Ret)
        (st' : List CallFrame),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 p pcoM "todo") (.exec (.fn fr) st, s) →
        headInst pcoM fr = none →
        machineT {} pcoM (oracleOf6 p pcoM "todo") (.exec (.fn fr) st, s) = .ret l' (.inl y') →
        y'.1 = .ret r st' →
        st' = st ∧ ∃ (μ : MemMap) (x : VPos) (lk : Link), ChainCtx p ws pcoM μ s1.mem.blocks.size ∧
          RetF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") μ x lk r y'.2 ∧
          StackF6 p ws pcoM F genv (oracleOf6 p pcoM "todo") μ x lk st :=
  fun p ws F genv fn l s1 hSet fr st s _y' _l' _r _st' hy hT hstep hy' =>
    retF6_of_chainTerm (chainF6_pco p ws F genv fn l s1 hSet _ hy) hT hstep hy'

/-- A terminator step of a function frame that returns: the returning function and the length of
the stack it returns onto. -/
def retStepB (m : Module) (o : Orc) : MCfg → Option (FnId × Nat)
  | y@(.exec (.fn fr) _, _) => match headInst m fr with
    | none => match step? m o y with
      | some (_, (.ret _ st', _)) => some (fr.fn, st'.length)
      | _ => none
    | some _ => none
  | _ => none

/-- **The returning frames of `ptr_callee_out.ll`** (at the stand-in `oP`): `@put` (fn 0) and `@get`
(fn 1) return onto `@main` above the start frame (stack length 2), and `@main` (fn 2) onto the start
frame (length 1). These are the three places `retF6_pco_reached` applies. -/
theorem pco_rets : (runG pcoM 2 "todo" oP 40).filterMap (retStepB pcoM oP) = [(0, 2), (1, 2), (2, 1)] := by
  decide +kernel

/-- The case of a configuration whose step goes to a `.ret` configuration. -/
def retFromB (m : Module) (o : Orc) (y : MCfg) : Option Nat :=
  match step? m o y with
  | some (_, (.ret _ _, _)) => some (caseB m y)
  | _ => none

/-- **Where the run's returns come from** (the census `retF6_pco_reached` is read against). The steps of `ptr_callee_out.ll` (at `oP`) into
a `.ret` configuration are the three terminator steps of `pco_rets` (case 3, where
`retF6_pco_reached` gives `RetF6` through `retPin3`) and the start frame's exit (case 6), which ends
the run at `.ret r []` (`ChainAt`'s `st = []` disjunct, no `RetF6`). So `retF6_pco_reached` covers
every function return of the run, and a return clause read at the exit step would need `RetF6` at
`.ret r []`, which the current `ChainAt` does not ask for (`chain_ret_nil_mainargs`). -/
theorem pco_ret_from : (runG pcoM 2 "todo" oP 40).filterMap (retFromB pcoM oP) = [3, 3, 3, 6] := by
  decide +kernel

end Equiv.Whole.ArgvStrChainInstExamples
