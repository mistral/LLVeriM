import Equiv.Whole.StartLinkStepRet
import Equiv.Whole.StartLinkRetEnvResume
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
/-!
# The `.ret` function-frame arm's reach fact: the resumed frame is F4-shaped

`RetFnCase` (StartLinkStepRet) resumes a suspended function frame `fr` with a result
`r` at a configuration `xU.1 = .ret r (.fn fr :: st)` of the unlinked half of the pair. `fnResume`
(FVM Step.lean:1268) is only the F4 path when `fr` has F4's call shape and `r` is a value:

* `fr.copyCharge = 0` (so `releaseCopies` is a no-op), `fr.k = .inst` (no `invoke`, so the `.inst`
  branch), `fr.site.attrs = {}`, `fr.site.retAttrs = {}`, `fr.site.md = {}`, every call-site
  argument's attributes `{}`, `fr.calleeRet = {}`, `fr.calleeLate = {}` (so `callResult` is the
  plain value): together `UBFreeOracleIndepB.FrameF4 fr`;
* `r` is not an unwind (so the `.unwind` branch, `padFor`/`unwindArgs`, never runs).

Both are the A route's `ReachL` invariant `UBFreeOracleIndepAStack.stackOkL_of_reach`
(`resumeF4_of_reach : ResumeF4Stmt`), at `InSetting`, which `Hyp` and `ArgcFileOk` (start-link
premise (h)) give (`StartLinkByteReadReach.inSetting_of_hyp`). The unlinked oracle of the pair is
`o` itself (address-free form), so `PairEB`'s first component is the needed `ReachL m f args o`.

The remaining declarations:

* `FnResumeRR_stmt`: the internal interface Prop for `rrAt_fnResume`
  (StartLinkStepRetFn);
* `machineT_ret_fn`, `stepSim_of_RRAt_resume_fn`: StartLinkRetEnvResume:107/116 for a
  function frame;
* `fn_of_reach`: the resumed frame's function exists in `m` (`machOk_of_reach`'s `Chain.cons`, then
  `Susp`), needed since `Ext` only goes from `m` to `lm`;
* `retFnCase_of_rr : FnResumeRR_stmt → StartLinkStepRet.RetFnCase`, the assembly.

No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRetFrame

open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepMem
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)

/-! ## The interface to the arm's `RRAt` (`rrAt_fnResume`) -/

/-- **`fnResume` under the renaming** (internal interface Prop between this file and
StartLinkStepRetFn, which proves it as `rrAt_fnResume`; not a premise of any
statement): at an F4-shaped suspended frame of a function of `m` and a value result, resuming it in
`m` and its renaming in `lm` are `RRAt`-related at `StRen` states, the resumed frames by
`renCallFrame` and a returned result by `renRet`. -/
def FnResumeRR_stmt : Prop :=
  ∀ (m lm : Module), StartLinkWf.Ext m lm → Equiv.Corr.InF4L m →
  ∀ (fr : FnFrame) (fn : Func) (r : Ret), m.funcs[fr.fn]? = some fn → FrameF4 fr →
    (∀ e, r ≠ .unwind e) →
  ∀ (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc) (Z : List (BlockId × Nat))
    (sU sL : St),
    StRen c k δ Z startFn sU sL →
    letI : Who := Who.main
    RRAt SInv.top c k δ startFn oU oL
      (fun y y' => match y, y' with
        | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
        | .inr r0, .inr r0' => r0' = renRet c.ren r0
        | _, _ => False)
      (fnResume m fr r : M (CallFrame ⊕ Ret)) (fnResume lm (renFnFrame c.ren fr) (renRet c.ren r))
      Z sU sL

/-- **The resumed frame of a reached `.ret` is F4-shaped, and the result is not an unwind**
(`RetFnCase`'s premises: `Hyp`, `ArgcFileOk`, the pair, the configuration). -/
theorem frameF4_of_pair {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) {xU xL : MCfg} {r : Ret} {fr : FnFrame}
    {st : List CallFrame} (hP : PairEB m lm file f args o xU xL)
    (hx : xU.1 = .ret r (.fn fr :: st)) :
    FrameF4 fr ∧ ∀ e, r ≠ .unwind e := by
  obtain ⟨c, s⟩ := xU
  simp only at hx
  subst hx
  exact UBFreeOracleIndepAStack.resumeF4_of_reach m f args o
    (StartLinkByteReadReach.inSetting_of_hyp h hA) r fr st s hP.1.1

/-- The fields `fnResume` reads, spelled out (`frameF4_of_pair`): no copies to release, a plain
`call` continuation, the F4 call site, no callee return or late attributes, and a value result. -/
theorem frame_fields_of_pair {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) {xU xL : MCfg} {r : Ret} {fr : FnFrame}
    {st : List CallFrame} (hP : PairEB m lm file f args o xU xL)
    (hx : xU.1 = .ret r (.fn fr :: st)) :
    fr.copyCharge = 0 ∧ fr.k = .inst ∧ fr.site.attrs = {} ∧ fr.site.retAttrs = {} ∧
      fr.site.md = {} ∧ (∀ a ∈ fr.site.args, a.attrs = {}) ∧ fr.calleeRet = {} ∧
      fr.calleeLate = {} ∧ ∃ v, r = .ret v := by
  obtain ⟨⟨hk, ha, hra, hmd, hargs, hc, hcr, hcl⟩, hr⟩ := frameF4_of_pair h hA hP hx
  refine ⟨hc, ?_, ha, hra, hmd, hargs, hcr, hcl, ?_⟩
  · cases hfk : fr.k with
    | inst => rfl
    | invoke n u => exact absurd hfk (hk n u)
  · cases r with
    | ret v => exact ⟨v, rfl⟩
    | unwind e => exact absurd rfl (hr e)

/-! ## The machine step at a function frame (copies of StartLinkRetEnvResume:107/116) -/

theorem machineT_ret_fn (m : Module) (o : Orc) (r : Ret) (fr : FnFrame) (st : List CallFrame)
    (s : St) :
    machineT {} m o (.ret r (.fn fr :: st), s) =
      (letI : Who := Who.main
       route <$> ((retK st <$> (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s)) :=
  rfl

/-- **The step simulation at a `.ret r (.fn fr :: st)` configuration from `RRAt` of `fnResume`**
(copy of `StartLinkRetEnvResume.stepSim_of_RRAt_resume` for a function frame; the stack below
is kept). -/
theorem stepSim_of_RRAt_resume_fn {m lm : Module} {oU oL : Orc} {I : SInv} {c : Cut} {k : Off}
    {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId} {sf : FnFrame} {r : Ret} {fr : FnFrame}
    {st stL : List CallFrame} {sU sL : St}
    (hst : StackRel c.ren sf st stL)
    (h : letI : Who := Who.main
      RRAt I c k δ startFn oU oL
        (fun y y' => match y, y' with
          | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
          | .inr r0, .inr r0' => r0' = renRet c.ren r0
          | _, _ => False)
        (fnResume m fr r : M (CallFrame ⊕ Ret))
        (fnResume lm (renFnFrame c.ren fr) (renRet c.ren r)) Z sU sL) :
    (∀ l yU, machineT {} m oU (.ret r (.fn fr :: st), sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL (.ret (renRet c.ren r) (.fn (renFnFrame c.ren fr) :: stL), sL) =
        .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r0, machineT {} m oU (.ret r (.fn fr :: st), sU) = .ret l (.inr r0) →
      ∃ r', machineT {} lm oL (.ret (renRet c.ren r) (.fn (renFnFrame c.ren fr) :: stL), sL) =
        .ret l (.inr r') ∧ r'.1 = r0.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.ret r (.fn fr :: st), sU) = .div d →
      machineT {} lm oL (.ret (renRet c.ren r) (.fn (renFnFrame c.ren fr) :: stL), sL) =
        .div d) := by
  letI : Who := Who.main
  obtain ⟨hR, hD⟩ := h
  refine ⟨fun l yU hy => ?_, fun l r0 hy => ?_, fun d hy => ?_⟩
  · rw [machineT_ret_fn, SemM.run_map] at hy
    cases hrun : (fnResume m fr r : M (CallFrame ⊕ Ret)).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨y, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', y', t', hL, hrel, hs, _⟩ := hR l0 y t hrun
      refine ⟨Z', ?_⟩
      rw [machineT_ret_fn, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases y with
      | error e0 => cases hy
      | ok a =>
        cases y' with
        | error e0 => exact hrel.elim
        | ok b =>
          simp only [ExRel] at hrel
          cases a with
          | inl cf =>
            cases b with
            | inr _ => exact hrel.elim
            | inl cf' =>
              simp only at hrel
              subst hrel
              cases hy
              exact ⟨_, rfl, ⟨hs, rfl, hst⟩⟩
          | inr r1 =>
            cases b with
            | inl _ => exact hrel.elim
            | inr r1' =>
              simp only at hrel
              subst hrel
              cases hy
              exact ⟨_, rfl, ⟨hs, rfl, hst⟩⟩
  · rw [machineT_ret_fn, SemM.run_map] at hy
    cases hrun : (fnResume m fr r : M (CallFrame ⊕ Ret)).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨y, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', y', t', hL, hrel, hs, _⟩ := hR l0 y t hrun
      rw [machineT_ret_fn, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases y with
      | ok a =>
        cases a with
        | inl _ => cases hy
        | inr _ => cases hy
      | error e0 =>
        cases y' with
        | ok b => exact hrel.elim
        | error e1 =>
          simp only [ExRel] at hrel
          subst hrel
          cases hy
          exact ⟨_, rfl, rfl⟩
  · rw [machineT_ret_fn, SemM.run_map] at hy
    cases hrun : (fnResume m fr r : M (CallFrame ⊕ Ret)).run oU sU with
    | ret l0 p => rw [hrun, T.map_ret, T.map_ret] at hy; cases hy
    | div d0 =>
      rw [hrun] at hy
      cases hy
      rw [machineT_ret_fn, SemM.run_map, hD _ hrun]
      rfl

/-! ## The resumed frame's function exists -/

open UBFreeOracleIndepAFnStepRetPlaced in
/-- **The resumed function frame's function exists in `m`**: at a reached unlinked
`.ret r (.fn fr :: st)` configuration, `fr` is suspended in the chain of the machine invariant
(`machOk_of_reach` at `frameSteps_setting`), and `Susp` of a function frame names its function. -/
theorem fn_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o) {r : Ret} {fr : FnFrame}
    {st : List CallFrame} {s : St} (hx : ReachL m f args o (.ret r (.fn fr :: st), s)) :
    ∃ fn, m.funcs[fr.fn]? = some fn := by
  obtain ⟨c₀, hM⟩ :=
    machOk_of_reach hC (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting _ _ _ _ hC) hx
  obtain ⟨g, c, hch, -⟩ := hM
  cases hch with
  | root hR => exact absurd hR (by simp [IR.Sound.RootFrame])
  | cons _ hS =>
    obtain ⟨-, fn, hfn, -⟩ := hS
    exact ⟨fn, hfn⟩

/-! ## The assembly -/

/-- **`RetFnCase` from the resume's `RRAt`** (`FnResumeRR_stmt`,
`rrAt_fnResume`), as `StartLinkRetEnvResume.stepSim_ret_env`: the reach facts (`FrameF4 fr`, `r` not
an unwind, `fr`'s function in `m`) at the unlinked half of the pair, `Ext m lm` and `InF4L m` from
`Hyp`, and the linked configuration from `Rel` (the resumed frame heads `StackRel`'s prefix, since
`st ≠ []`). -/
theorem retFnCase_of_rr (hRR : FnResumeRR_stmt) : StartLinkStepRet.RetFnCase := by
  intro p m lm file f args o h hAc δ Z sf xU xL r fr st hP hx hst _hO hR
  letI : Who := Who.main
  have hC := StartLinkByteReadReach.inSetting_of_hyp h hAc
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p h.inF4) h.inF4 h.sp h.corr
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨hF4, hnu⟩ := frameF4_of_pair h hAc hP hx
  obtain ⟨mcU, sU⟩ := xU
  simp only at hx
  subst hx
  obtain ⟨fn, hfn⟩ := fn_of_reach hC hP.1.1
  obtain ⟨hs, hcfg⟩ := hR
  obtain ⟨mcL, sL⟩ := xL
  cases mcL with
  | call _ _ => exact hcfg.elim
  | exec _ _ => exact hcfg.elim
  | ret r' stL =>
    obtain ⟨hr, pre, hpre, hpreL⟩ := hcfg
    cases pre with
    | nil =>
      simp only [rootStack, List.nil_append, List.cons.injEq] at hpre
      exact absurd hpre.2 hst
    | cons fr0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨rfl, rfl⟩ := hpre
      simp only [List.map_cons, List.cons_append] at hpreL
      subst hpreL hr
      exact stepSim_of_RRAt_resume_fn (lm := lm) ⟨pre', rfl, rfl⟩
        (hRR m lm hext hm fr fn r hfn hF4 hnu _ _ δ _ _ _ Z sU sL hs)

end Equiv.Whole.StartLinkRetFrame
