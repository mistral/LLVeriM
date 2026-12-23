import Equiv.Whole.StartLinkStepEnvKit
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv

/-!
# `stepSim_stmt .env`: the `putchar` arm

`envCase_putchar : EnvCase (QFn .putchar)` (`StartLinkStepEnv`), at the instance, from the kit
(`StartLinkStepEnvKit`) and its three named statements (`ActsReachU_stmt`, `AttrsReachU_stmt`,
`StartActPlain_stmt`), taken as named premises (discharged at the assembly).

| argument of the reached `putchar` frame | both sides | why |
|---|---|---|
| `[.int 32 (.val x)]` | write the low byte, return it (`LibIOEnvAt.L.putchar_env_full'`'s run), the state with two environment draws | `OutOkAt` on both sides (`outOkU`, `outOkL`), prelude and `pending` from `PlainAttrs` and kinds-free activations |
| `[.int 32 .poison]` | the prelude's UB, state unchanged (`LibIOF4.L.putchar_env_poison`) | — |
| any other | none: `EnvFrame.ArgsOk` (`MachOk` along `ReachL`, `frameSteps_setting`) and `putchar`'s prototype `i32 (i32)` | — |

The linked frame is the unlinked one with its arguments renamed (`linked_env`); an integer argument is
kept by `renVal`. The two environment draws keep `StRen` (`stRen_bumpE`: `tickE` moves by one on both
sides). No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvPutchar
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit
set_option autoImplicit false

/-! ## The machine step from the environment step -/

theorem machineT_env_ok (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s s' : St)
    (l : List Event) (r : Ret)
    (h : (letI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
      .ret l (.ok (.inr (.inl r)), s')) :
    machineT {} m o (.exec (.env e) st, s) = .ret l (.inl (.ret r st, s')) := by
  rw [machineT_env, SemM.run_map, h, T.map_ret, T.map_ret]
  rfl

theorem machineT_env_err (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s s' : St)
    (l : List Event) (err : _)
    (h : (letI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.error err, s')) :
    machineT {} m o (.exec (.env e) st, s) = .ret l (.inr (.error err, s')) := by
  rw [machineT_env, SemM.run_map, h, T.map_ret, T.map_ret]
  rfl

/-! ## The `putchar` step, with its final state -/

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOEnvAt

/-- `LibIOEnvAt.L.putchar_env_full'` with the final state named: two environment draws. -/
theorem putchar_env_eq (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc)
    (s : St)
    (hk : OutOkAt e.attrs o s) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))),
          HasTicks.bump (HasTicks.bump s .env) .env) := by
  have hk' : OutOkAt e.attrs o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) :=
    hk.congr (tick_setActs _ _ _)
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run' _ _ _ _ _ _ hk' hos, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

end L

/-! ## `StRen` across environment draws -/

theorem stRen_bumpE {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)}
    {sf : FnId} {sU sL : St} (hS : StRen c k δ Z sf sU sL) :
    StRen c k δ Z sf (HasTicks.bump sU .env) (HasTicks.bump sL .env) :=
  { hS with
    tickI := by simpa [HasTicks.bump, Ticks.bump] using hS.tickI
    tickE := by
      have := hS.tickE
      simp [HasTicks.bump, Ticks.bump] at this ⊢
      omega }

/-! ## The argument of a reached `putchar` frame -/

/-- **A reached `putchar` frame has one `i32` argument** (`EnvFrame.ArgsOk` of `MachOk`, along
`ReachL`, and `putchar`'s prototype). -/
theorem putchar_args {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s)) (hne : st ≠ [])
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar) :
    ∃ v : PVal 32, e.args = [.int 32 v] := by
  have hC := inSetting_of_hyp h hA
  obtain ⟨c₀, hM⟩ := UBFreeOracleIndepAFnStepRetPlaced.machOk_of_reach hC
    (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting _ _ _ _ hC) hx
  obtain ⟨fr, st', rfl⟩ : ∃ fr st', st = fr :: st' := by
    cases st with
    | nil => exact absurd rfl hne
    | cons fr st' => exact ⟨fr, st', rfl⟩
  obtain ⟨g, c, -, ⟨-, -, dc', hd', h1, h2, -⟩, -⟩ := hM
  rw [hd] at hd'; cases hd'
  have hty := Equiv.Corr.ty_of_builtin hb
  rw [hty] at h1 h2
  simp only [Libc.Fn.ty] at h1 h2
  have hl : e.args.length = 1 := by simpa using h2
  rw [List.take_of_length_le (by simp [hl])] at h1
  obtain ⟨a, ha, hat⟩ := LLVM2Lean.IR.Sound.args_one h1
  obtain ⟨v, rfl⟩ := LLVM2Lean.IR.Sound.Typing.int_iff.mp hat
  exact ⟨v, ha⟩

/-! ## The arm -/

/-- **The `putchar` arm** of `stepSim_stmt .env`, under the kit's three named statements. -/
theorem envCase_putchar (hAc : ActsReachU_stmt) (hAt : AttrsReachU_stmt)
    (hSP : StartActPlain_stmt) : EnvCase (QFn .putchar) := by
  have hSK := startActKinds_of_plain hSP
  intro p m lm file f args o h hA _hF δ Z sf xU xL e st hP hIn hx hQ hO hR
  obtain ⟨hex, hst, dc, hd, hb⟩ := hQ
  obtain ⟨stL, hxL, hSt⟩ := linked_env hR.cfg hx
  obtain ⟨cU, sU⟩ := xU
  obtain ⟨cL, sL⟩ := xL
  simp only at hx hxL
  subst hx hxL
  have hne : st ≠ [] := hIn
  have hReach : ReachL m f args (oU m lm file o) (.exec (.env e) st, sU) := hP.1.1
  have hpa := paramAttrsU h hA hd
  have hdL := decls_link h.link hd
  obtain ⟨v, hargs⟩ := putchar_args h hA hReach hne hd hb
  have hargsL : (renEnvFrame (Cut.ofLink m lm).ren e).args = [.int 32 v] := by
    simp [renEnvFrame, hargs]
  have hdL' : lm.decls[(renEnvFrame (Cut.ofLink m lm).ren e).decl]? = some dc := hdL
  have hstL : (renEnvFrame (Cut.ofLink m lm).ren e).started = false := hst
  have hexL : (renEnvFrame (Cut.ofLink m lm).ren e).exit = none := hex
  cases v with
  | poison =>
    have hpo : e.args = [Val.poisonOf (.int 32)] := hargs
    have hpoL : (renEnvFrame (Cut.ofLink m lm).ren e).args = [Val.poisonOf (.int 32)] := hargsL
    have hU := machineT_env_err m (oU m lm file o) e st sU sU _ _
      (LibIOF4.L.putchar_env_poison m e dc _ sU hd hb hst hex hpo hpa)
    have hL := machineT_env_err lm (oL m lm file o) _ stL sL sL _ _
      (LibIOF4.L.putchar_env_poison lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ sL hdL' hb hstL
        hexL hpoL hpa)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy
      exact ⟨_, hL, rfl⟩
    · rw [hU] at hy; cases hy
  | val x =>
    have hpl := hAt p m lm file f args o h e st sU hReach
    have hK : sU.acts.all (·.kindsFree) = true := kinds_of_plain (hAc p m lm file f args o h _ hReach)
    have hKL := kindsL_of_rel hR.st hK (hSK p m lm file f args o h _ hP.1.2)
    have hos := osU_hyp h hReach
    have hosL := osL_of_rel hR.st hos
    have hU := machineT_env_ok m (oU m lm file o) e st sU _ _ _
      (putchar_env_eq m e dc x _ sU (outOkU h _ _) hd hb (replaces_putchar m) hst hex
        (LibIOPlainF4.putchar_prelude e dc x _ sU hpl hargs hpa hK) hpl.noreturn hpa
        (LibIOPlainF4.pending_none .putchar e dc m sU.acts hpl hK (mayRunThreadsU h)) hos)
    have hplL : LibIOPlainF4.PlainAttrs (renEnvFrame (Cut.ofLink m lm).ren e).attrs := hpl
    have hL := machineT_env_ok lm (oL m lm file o) _ stL sL _ _ _
      (putchar_env_eq lm (renEnvFrame (Cut.ofLink m lm).ren e) dc x _ sL (outOkL h hO hR.st _) hdL' hb
        (replaces_putchar lm) hstL hexL
        (LibIOPlainF4.putchar_prelude (renEnvFrame (Cut.ofLink m lm).ren e) dc x _ sL hplL hargsL hpa
          hKL) hplL.noreturn hpa
        (LibIOPlainF4.pending_none .putchar (renEnvFrame (Cut.ofLink m lm).ren e) dc lm sL.acts hplL
          hKL (mayRunThreadsL h)) hosL)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
      exact ⟨Z, _, hL, ⟨stRen_bumpE (stRen_bumpE hR.st), by simp [renRet], hSt⟩⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy

end Equiv.Whole.StartLinkStepEnvPutchar
