import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkFreeOff0
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.UBFreeOracleIndepARootOff

/-!
# `stepSim_stmt .env`: the arms

The arms of `StartLinkStepEnv.EnvCase` (one per `.env` case of the step), proved at the
instance under `GlueF3.ArgcFileOk m file` (h). Proved here: no declaration (vacuous), a started
built-in (silent `hang` on both sides), exit processing (`.exit c` on both sides). The `putchar`
arm is `StartLinkStepEnvPutchar.envCase_putchar`; `puts`/`free` are in
`StartLinkStepEnvFreePuts`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv
set_option autoImplicit false

theorem machineT_env (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St) :
    machineT {} m o (.exec (.env e) st, s) =
      (letI : Who := Who.main
       route <$> ((execK st <$> (envStep {} m e : M StepRes)).run o s)) := rfl

theorem decls_link {m lm : Module} (h : Start.link m = .ok lm) {i : Nat} {dc : Decl}
    (hd : m.decls[i]? = some dc) : lm.decls[i]? = some dc := by
  obtain ⟨main, start, rfl⟩ := StartLinkInit.link_eq h
  have hi : i < m.decls.size := (Array.getElem?_eq_some_iff.mp hd).1
  simp only [Start.linkWith]
  rw [Array.getElem?_append_left hi, hd]


theorem machineT_exit_status (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St)
    (c : _) (he : e.exit = some (.status c)) (hh : s.atexit.handlers = []) :
    machineT {} m o (.exec (.env e) st, s) = .ret [] (.inr (.error (.exit c), s)) := by
  rw [machineT_env]
  have hE : (letI : Who := Who.main; (envStep {} m e : M StepRes)) =
      (letI : Who := Who.main; exitStep m e (.status c)) := by
    unfold envStep; simp only [he]
  rw [hE]
  unfold exitStep
  rw [SemM.run_map, SemM.run_bind, run_get]
  simp only [T.ret_bind, hh]
  rfl

theorem machineT_started (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St)
    (dc : Decl) (fn : Libc.Fn) (he : e.exit = none) (hd : m.decls[e.decl]? = some dc)
    (hb : dc.builtin? = some fn) (hs : e.started = true) :
    machineT {} m o (.exec (.env e) st, s) = .ret [] (.inl (.exec (.env e) st, s)) := by
  rw [machineT_env]
  unfold envStep
  simp only [he, Module.decl?, hd, hb, hs, pure_bind, ↓reduceIte]
  rfl


/-- The linked configuration of an `MRel`-related environment frame. -/
theorem linked_env {ren : BlockId → BlockId} {sf : FnFrame} {xU xL : MCfg} {e : EnvFrame}
    {st : List CallFrame} (hR : MRel ren sf xU.1 xL.1) (hx : xU.1 = .exec (.env e) st) :
    ∃ stL, xL.1 = .exec (.env (renEnvFrame ren e)) stL ∧ StackRel ren sf st stL := by
  obtain ⟨cU, sU⟩ := xU
  obtain ⟨cL, sL⟩ := xL
  simp only at hx hR ⊢
  subst hx
  cases cL with
  | call c st' => exact hR.elim
  | ret r st' => exact hR.elim
  | exec fr st' =>
    obtain ⟨h1, h2⟩ := hR
    subst h1
    exact ⟨st', rfl, h2⟩

/-- `InSetting` of the unlinked run at `o`, from `Hyp` and `ArgcFileOk`. -/
theorem inSetting_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) :
    UBFreeOracleIndepAReach.InSetting m f args (oU m lm file o) :=
  ⟨p, file, ⟨h.inF4, h.sp, h.corr, StartLinkFreeOff0.fileOk_of_startFileOk h.fileOk, hA⟩, h.start,
    h.lib⟩

/-- **The arm with no declaration** is vacuous: a reached environment frame not in exit
processing has its declaration (`ArgvStrEq.shapeMS_reach`). -/
theorem envCase_noDecl : EnvCase QNoDecl := by
  intro p m lm file f args o h _hA _hF δ Z sf xU xL e st hP _hIn hx hQ _hO _hR
  exfalso
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr h.corr.1 (Equiv.Corr.lower_F4 p h.inF4)
  have hS := ArgvStrEq.shapeMS_reach (ArgvStrEq.noResume_of_corrP h.corr) hdb hP.1.1
  rw [hx] at hS
  rcases hS.1 with h1 | ⟨dc, hdc⟩
  · exact h1 hQ.1
  · rw [hQ.2] at hdc; cases hdc

/-- **A started built-in** steps silently on both sides (`Libc.Res.hang`), keeping `Rel`. -/
theorem envCase_started : EnvCase QStarted := by
  intro p m lm file f args o h _hA _hF δ Z sf xU xL e st _hP _hIn hx hQ _hO hR
  obtain ⟨hex, hst, dc, fn, hd, hb⟩ := hQ
  obtain ⟨stL, hxL, _⟩ := linked_env hR.cfg hx
  have hU : machineT {} m (oU m lm file o) xU = .ret [] (.inl xU) := by
    obtain ⟨cU, sU⟩ := xU; simp only at hx; subst hx
    exact machineT_started m _ e st sU dc fn hex hd hb hst
  have hL : machineT {} lm (oL m lm file o) xL = .ret [] (.inl xL) := by
    obtain ⟨cL, sL⟩ := xL; simp only at hxL; subst hxL
    exact machineT_started lm _ _ stL sL dc fn hex (decls_link h.link hd) hb hst
  refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
  · rw [hU] at hy; cases hy
    exact ⟨Z, xL, hL, hR⟩
  · rw [hU] at hy; cases hy
  · rw [hU] at hy; cases hy

/-- **Exit processing** inside `main`'s run is an `exit` call's frame (`BotL`), with no handler
(`handlers_of_reach`): both sides end with `.exit c`. -/
theorem envCase_exit : EnvCase QExit := by
  intro p m lm file f args o h hA _hF δ Z sf xU xL e st hP hIn hx hQ _hO hR
  have hC := inSetting_of_hyp h hA
  have hB := UBFreeOracleIndepARootOff.botL_of_reach hC hP.1.1
  have hH := UBFreeOracleIndepAEnvFacts.handlers_of_reach hC hP.1.1
  rw [hx] at hB
  have hne : st ≠ [] := by
    have := hIn; unfold InMain at this; rw [hx] at this; exact this
  obtain ⟨how, hhow⟩ := Option.ne_none_iff_exists'.mp hQ
  obtain ⟨c, rfl⟩ := hB.1 hne how hhow
  obtain ⟨stL, hxL, _⟩ := linked_env hR.cfg hx
  have hHL : xL.2.atexit.handlers = [] := by rw [hR.st.atexit, hH]; rfl
  have hU : machineT {} m (oU m lm file o) xU = .ret [] (.inr (.error (.exit c), xU.2)) := by
    obtain ⟨cU, sU⟩ := xU; simp only at hx hH; subst hx
    exact machineT_exit_status m _ e st sU c hhow hH
  have hL : machineT {} lm (oL m lm file o) xL = .ret [] (.inr (.error (.exit c), xL.2)) := by
    obtain ⟨cL, sL⟩ := xL; simp only at hxL hHL; subst hxL
    exact machineT_exit_status lm _ _ stL sL c hhow hHL
  refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
  · rw [hU] at hy; cases hy
  · rw [hU] at hy; cases hy
    exact ⟨_, hL, rfl⟩
  · rw [hU] at hy; cases hy

end Equiv.Whole.StartLinkStepEnvArms
