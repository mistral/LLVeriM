import Equiv.Whole.StartLinkStepKit
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.UBFreeOracleIndepARootOff

/-!
# StartLink R, `.ret` arm: resuming a suspended environment frame (option (4))

This arm is independent of the environment. The twin of the
`.call` arm A1 (`StartLinkCallEnvFrame`). A `.ret r (.env e :: st)` configuration steps by
`EnvFrame.resume e r` (`mstep`'s `.ret r (susp :: st)` case, FVM Machine/Frame.lean:186; `sem`'s
`resume`, Sem/Env.lean:199; `EnvFrame.resume`, Sem/Callback.lean:2282):

* `exit = some .main` (the start frame): `.ret v` stores `v` in the frame (`exit := some (.ret v)`)
  and sets the exit flag; `.unwind p` passes through;
* `exit = some (.ret _)` or `some (.status _)` (exit processing): `.ret v` gives the frame back
  unchanged, `.unwind p` is `trap`;
* `exit = none` (a callback's result into an acting environment frame): the late claims, the
  environment holds the result's pointers, they escape.

While `main` runs (`InMain`: `1 < st.length + 1`) the resumed frame is above the start frame, so on
the unlinked run it is neither the start frame's kind (`UBFreeOracleIndepARootOff.botL_of_reach`:
only the bottom frame can be) nor acting (`ArgvStrEq.shapeMS_reach`: a suspended environment frame
is in exit processing): `exit = some (.status c)` (`exit_status_of_reach`). There the resume is pure on
both sides (`.ret`) or `trap` on both (`.unwind`), the state untouched, and `renEnvFrame` renames
only `args`, so the frames are `renCallFrame`-related: `RR` for every side invariant `I`.

* `rr_resume_env`: the resume under the renaming, for a frame in exit processing other than the
  start frame's (`hex`, `hmain`; lemma premises, discharged by `exit_status_of_reach`).
* `exit_status_of_reach`: the frame fact at a reached unlinked `.ret` configuration in `main`.
* `stepSim_of_RRAt_resume`: `StepSim`'s three conclusions at a `.ret r (.env e :: st)` configuration
  from `RRAt` of the resume (the stack below is kept).
* `stepSim_ret_env`: the machine step from `Rel` at a reached unlinked configuration in `main`.

No new hypothesis: `hC`/`hx` are `InSetting` (from `stepSim_stmt`'s premises, `inSetting_of_hyp`)
and the unlinked half of `ReachPair`; `InMain` and `Rel` are `StepSim`'s.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen

namespace Equiv.Whole.StartLinkRetEnvResume
open Equiv.Whole.StartLinkRel
set_option autoImplicit false

section
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **R1**: resuming an environment frame in exit processing (not the start frame) under the
renaming: the frame back (`.ret`) or `trap` (`.unwind`) on both sides, the state untouched. -/
theorem rr_resume_env {e : EnvFrame} {r : Ret} (hex : e.exit ≠ none)
    (hmain : e.exit ≠ some .main) :
    RR I c k δ startFn oU oL
      (fun y y' => match y, y' with
        | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
        | .inr r0, .inr r0' => r0' = renRet c.ren r0
        | _, _ => False)
      (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))
      (EnvFrame.resume (renEnvFrame c.ren e) (renRet c.ren r)) := by
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp hex
  have hh' : (renEnvFrame c.ren e).exit = some h := hh
  cases h with
  | main => exact absurd hh hmain
  | ret w =>
    cases r with
    | ret v =>
      simp only [EnvFrame.resume, renRet, hh, hh']
      exact RR.pure rfl
    | unwind _ =>
      simp only [EnvFrame.resume, renRet, hh, hh']
      exact RR.bind (RR.emit _) fun _ _ _ => RR.throw _
  | status w =>
    cases r with
    | ret v =>
      simp only [EnvFrame.resume, renRet, hh, hh']
      exact RR.pure rfl
    | unwind _ =>
      simp only [EnvFrame.resume, renRet, hh, hh']
      exact RR.bind (RR.emit _) fun _ _ _ => RR.throw _

end

/-! ## The frame fact at a reached configuration -/

open UBFreeOracleIndepARootOff in
/-- **A frame resumed while `main` runs is in exit processing with a status**: at a reached
unlinked `.ret r (.env e :: st)` configuration with `st ≠ []`, `e` is not the bottom frame, so it is
not the start frame's kind (`botL_of_reach`), and it is suspended, so it is in exit processing
(`shapeMS_reach`). -/
theorem exit_status_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x)
    {r : Ret} {e : EnvFrame} {st : List CallFrame} (hc : x.1 = .ret r (.env e :: st))
    (hst : st ≠ []) : ∃ w, e.exit = some (.status w) := by
  have hB := botL_of_reach hC hx
  obtain ⟨p, file, ⟨hp4, -, hcorr, -, -⟩, -, -⟩ := hC
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hcorr.1 (Equiv.Corr.lower_F4 p hp4)
  have hS := ArgvStrEq.shapeMS_reach (ArgvStrEq.noResume_of_corrP hcorr) hdb hx
  rw [hc] at hS hB
  have hsusp : e.exit ≠ none := hS.2 (.env e) (List.mem_cons_self ..)
  have hnl : NotLow (.env e) := hB.1 hst
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp hsusp
  obtain ⟨w, rfl⟩ := hnl h hh
  exact ⟨w, hh⟩

/-! ## The machine step -/

theorem machineT_ret_env (m : Module) (o : Orc) (r : Ret) (e : EnvFrame) (st : List CallFrame)
    (s : St) :
    machineT {} m o (.ret r (.env e :: st), s) =
      (letI : Who := Who.main
       route <$> ((retK st <$> (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))).run o s)) :=
  rfl

/-- **The step simulation at a `.ret r (.env e :: st)` configuration from `RRAt` of the resume**
(the `.ret` analogue of `StartLinkRelCtlArms.stepSim_of_RRAt`; the stack below is kept). -/
theorem stepSim_of_RRAt_resume {m lm : Module} {oU oL : Orc} {I : SInv} {c : Cut} {k : Off}
    {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId} {sf : FnFrame} {r : Ret} {e : EnvFrame}
    {st stL : List CallFrame} {sU sL : St}
    (hst : StackRel c.ren sf st stL)
    (h : letI : Who := Who.main
      RRAt I c k δ startFn oU oL
        (fun y y' => match y, y' with
          | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
          | .inr r0, .inr r0' => r0' = renRet c.ren r0
          | _, _ => False)
        (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))
        (EnvFrame.resume (renEnvFrame c.ren e) (renRet c.ren r)) Z sU sL) :
    (∀ l yU, machineT {} m oU (.ret r (.env e :: st), sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL (.ret (renRet c.ren r) (.env (renEnvFrame c.ren e) :: stL), sL) =
        .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r0, machineT {} m oU (.ret r (.env e :: st), sU) = .ret l (.inr r0) →
      ∃ r', machineT {} lm oL (.ret (renRet c.ren r) (.env (renEnvFrame c.ren e) :: stL), sL) =
        .ret l (.inr r') ∧ r'.1 = r0.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.ret r (.env e :: st), sU) = .div d →
      machineT {} lm oL (.ret (renRet c.ren r) (.env (renEnvFrame c.ren e) :: stL), sL) =
        .div d) := by
  letI : Who := Who.main
  obtain ⟨hR, hD⟩ := h
  refine ⟨fun l yU hy => ?_, fun l r0 hy => ?_, fun d hy => ?_⟩
  · rw [machineT_ret_env, SemM.run_map] at hy
    cases hrun : (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨y, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', y', t', hL, hrel, hs, _⟩ := hR l0 y t hrun
      refine ⟨Z', ?_⟩
      rw [machineT_ret_env, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases y with
      | error e => cases hy
      | ok a =>
        cases y' with
        | error e => exact hrel.elim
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
  · rw [machineT_ret_env, SemM.run_map] at hy
    cases hrun : (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨y, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', y', t', hL, hrel, hs, _⟩ := hR l0 y t hrun
      rw [machineT_ret_env, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases y with
      | ok a =>
        cases a with
        | inl _ => cases hy
        | inr _ => cases hy
      | error e =>
        cases y' with
        | ok b => exact hrel.elim
        | error e' =>
          simp only [ExRel] at hrel
          subst hrel
          cases hy
          exact ⟨_, rfl, rfl⟩
  · rw [machineT_ret_env, SemM.run_map] at hy
    cases hrun : (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)).run oU sU with
    | ret l0 p => rw [hrun, T.map_ret, T.map_ret] at hy; cases hy
    | div d0 =>
      rw [hrun] at hy
      cases hy
      rw [machineT_ret_env, SemM.run_map, hD _ hrun]
      rfl

/-- **R1 at the machine**: from `Rel` at a reached unlinked `.ret r (.env e :: st)` configuration
while `main` runs (`st ≠ []`, `InMain`), the resume steps in lock-step (`StepSim`'s three
conclusions at this configuration). -/
theorem stepSim_ret_env {m lm : Module} {f : FnId} {args : M (List Val)} {oU oL : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args oU)
    {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId} {sf : FnFrame}
    {r : Ret} {e : EnvFrame} {st : List CallFrame} {sU : St} {xL : MCfg}
    (hx : ReachL m f args oU (.ret r (.env e :: st), sU)) (hst : st ≠ [])
    (hR : Rel c k δ Z startFn sf (.ret r (.env e :: st), sU) xL) :
    (∀ l yU, machineT {} m oU (.ret r (.env e :: st), sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL xL = .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r0, machineT {} m oU (.ret r (.env e :: st), sU) = .ret l (.inr r0) →
      ∃ r', machineT {} lm oL xL = .ret l (.inr r') ∧ r'.1 = r0.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.ret r (.env e :: st), sU) = .div d → machineT {} lm oL xL = .div d) := by
  letI : Who := Who.main
  obtain ⟨w, hw⟩ := exit_status_of_reach hC hx rfl hst
  obtain ⟨hs, hcfg⟩ := hR
  obtain ⟨mcL, sL⟩ := xL
  cases mcL with
  | call _ _ => exact hcfg.elim
  | exec _ _ => exact hcfg.elim
  | ret r' stL =>
    obtain ⟨hr, pre, hpre, hpreL⟩ := hcfg
    -- the resumed frame is above the start frame: it heads `pre`
    cases pre with
    | nil =>
      simp only [rootStack, List.nil_append, List.cons.injEq] at hpre
      exact absurd hpre.2 hst
    | cons fr pre' =>
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨rfl, rfl⟩ := hpre
      simp only [List.map_cons, List.cons_append] at hpreL
      subst hpreL hr
      have hrr : RR SInv.top c k δ startFn oU oL
          (fun y y' => match y, y' with
            | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
            | .inr r0, .inr r0' => r0' = renRet c.ren r0
            | _, _ => False)
          (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))
          (EnvFrame.resume (renEnvFrame c.ren e) (renRet c.ren r)) :=
        rr_resume_env (by simp [hw]) (by simp [hw])
      exact stepSim_of_RRAt_resume (lm := lm) ⟨pre', rfl, rfl⟩ (hrr Z sU sL hs trivial)

end Equiv.Whole.StartLinkRetEnvResume
