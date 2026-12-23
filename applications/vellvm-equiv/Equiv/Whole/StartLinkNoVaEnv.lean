import Equiv.Whole.StartLinkNoVaKit
import Equiv.Whole.StartLinkActPlainArms
import Equiv.Whole.StartLinkNoVaExecF4
import Equiv.Whole.StartLinkStartActNoVa

/-!
# `NoVa`: the `envStep` arm at `PV`

The `envStep` argument `hE` of
`pvArms_lm_of` / `pv_reachLm_of` (`StartLinkNoVaArms`): at the linked module `lm` of an F4 program,
every environment frame with `e.attrs.mem = {}` steps keeping `PV s = PF s && NoVa s.acts`.

These are the `KeepsPV` twins of `StartLinkActPlainArms` (`keepsPF_envStepG`, `keepsPF_execStart`,
the `envStep` part of `pfArms_lm`) and of `PlainActsF4Leaves` / `PlainActsEnv`
(`keepsPF_exitLimits`, `keepsPF_withLimits`, `keepsPF_builtinResult`, `keepsPF_bind_res`). The only
activations written are `withLimits`' push, an `FnAttrs.envAct` (`va = none`,
`FnAttrs.envAct_va`), and its pop (a tail); `beginExit` is never reached, since no F4 builtin and no
`.start` builtin returns `Libc.Res.exit` (`rets_exec_F4`, `rets_execStart`).

The F4 builtins' own `KeepsPV` (`keepsPV_exec_F4`) is the leaf `StartLinkNoVaExecF4`;
`keepsPV_envStep_lm_of` takes it as an argument and `keepsPV_envStep_lm` discharges it. With the
call arm (`StartLinkStartActNoVa.startActNoVa_of_env`) this closes `StartActNoVa_stmt`
(`startActNoVa`).

Nothing here is assumed; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkNoVa

open Equiv.Ops
open Equiv.Whole.PlainActs (NotExit)
open Equiv.Whole.ArgvStrEq (af_exitStep nh_prelude he_readwrite declsBuiltin_of_inF6)
open Equiv.Whole.StartLinkActPlainArms (rets_execStart rets_withLimits_notExit)
open Equiv.Whole.StartLinkLinkedShape (DeclsSomeBuiltin)

section
variable [Who]

/-! ## A builtin's own limits -/

theorem keepsPV_exitLimits {stays : Bool} : KeepsPV (exitLimits stays : M Unit) := by
  unfold exitLimits
  split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.bind (KeepsPV.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
      fun _ => keepsPV_modify fun _ h => PV_setActs_tail h

/-- **A builtin run under its own limits keeps `PV`**: its activation is an `FnAttrs.envAct`
(plain, `readwrite`, `va = none`), popped on return. -/
theorem keepsPV_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite) (hx : KeepsPV x) :
    KeepsPV (withLimits e x stays) := by
  unfold withLimits
  refine FixesFrom.bind (KeepsPV.of_afProj (Fixes.afProj_of_nonHeap
    (LHeapFrame.access _ _))) fun mark => ?_
  refine FixesFrom.bind (keepsPV_modify fun _ h =>
    PV_setActs_cons (FnAttrs.envAct_rw he _).1 (FnAttrs.envAct_rw he _).2
      (FnAttrs.envAct_plain he _) (FnAttrs.envAct_va _ _) h) fun _ => ?_
  refine FixesFrom.bind hx fun r => ?_
  exact FixesFrom.bind keepsPV_exitLimits fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPV_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : KeepsPV (builtinResult e dc args v : M Val) := by
  refine KeepsPV.of_afProj ?_
  unfold builtinResult; rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]; af_fixes

end

/-- **A bind on a builtin's result that never begins exit processing** keeps `PV` from its
continuation at the other results (`keepsPF_bind_res`' twin). -/
theorem keepsPV_bind_res {β : Type} {x : M Libc.Res} {g : Libc.Res → M β} (hx : KeepsPV x)
    (hr : Rets NotExit x) (hret : ∀ v, KeepsPV (g (.ret v))) (htrap : KeepsPV (g .trap))
    (hhang : KeepsPV (g .hang)) (hnext : ∀ c, KeepsPV (g (.next c))) : KeepsPV (x >>= g) :=
  Equiv.Whole.PlainActs.FixesFrom.bind_of hx hr fun r h => by
    rcases r with v | c | _ | _ | c
    · exact hret v
    · exact (show False from h).elim
    · exact htrap
    · exact hhang
    · exact hnext c

/-! ## The `.start` built-ins -/

section
variable [Who]

/-- **The `.start` built-ins keep `PV`**: they keep `afProj` (`keepsPF_execStart`'s walk). -/
theorem keepsPV_execStart (op : Libc.StartFn) (args : List Val) :
    KeepsPV (Libc.execStart op args : M Libc.Res) := by
  refine KeepsPV.of_afProj ?_
  unfold Libc.execStart
  af_fixes
  all_goals first | exact Equiv.Ops.fixes_startVec _ _ | skip

/-! ## `envStep` over `DeclsSomeBuiltin` -/

/-- **`envStep` keeps `PV`** at a module whose declarations all have some built-in, given that
each one's run keeps `PV` and never begins exit processing (the twin of `keepsPF_envStepG`). -/
theorem keepsPV_envStepG (m : Module) (hdb : DeclsSomeBuiltin m)
    (hpa : ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {})
    (hX : ∀ (d : Nat) (dc : Decl) (f : Libc.Fn), m.decls[d]? = some dc → dc.builtin? = some f →
      ∀ (e : EnvFrame) (args : List Val), KeepsPV (Libc.exec {} m f e dc args : M Libc.Res))
    (hN : ∀ (d : Nat) (dc : Decl) (f : Libc.Fn), m.decls[d]? = some dc → dc.builtin? = some f →
      ∀ (e : EnvFrame) (args : List Val), Rets NotExit (Libc.exec {} m f e dc args : M Libc.Res))
    (e : EnvFrame) (he : e.attrs.mem = {}) :
    KeepsPV (envStep {} m e : M StepRes) := by
  unfold envStep
  cases hx : e.exit with
  | some how =>
    exact KeepsPV.of_afProj (af_exitStep m e how)
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      have h0 : ∀ (g : Decl → M StepRes), ((throwIllFormed "call: no such declaration" : M Decl)
          >>= g) = throwIllFormed "call: no such declaration" := fun _ => rfl
      rw [h0]
      exact FixesFrom.of_fixes (Fixes.throwThe' _)
    | some dc =>
      obtain ⟨f, hb⟩ := hdb _ _ hd
      have hp := hpa _ _ hd
      have this : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      have hW := fun args => keepsPV_withLimits (stays := Libc.Res.endsRun) e (he_readwrite he)
        (hX _ dc f hd hb e args)
      have hR := fun args => rets_withLimits_notExit e (hN _ dc f hd hb e args)
      have hP := KeepsPV.of_afProj (Fixes.afProj_of_nonHeap (nh_prelude f e dc))
      repeat' (first
        | with_reducible exact hP
        | with_reducible refine keepsPV_bind_res (hW _) (hR _) (fun _ => ?_) ?_ ?_ (fun _ => ?_)
        | with_reducible exact keepsPV_builtinResult _ _ _ _ hp
        | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
        | split
        | (dsimp only; done)
        | (refine KeepsPV.of_afProj ?_; af_fixes; done))

end

/-! ## The arm at `lm` -/

/-- **The `envStep` arm at the linked module**, given `KeepsPV` for F4's builtins (the `envStep`
half of `pfArms_lm`, at `PV`). -/
theorem keepsPV_envStep_lm_of
    (hF4 : ∀ (m : Module) {f : Libc.Fn}, F4Builtin f → ∀ (e : EnvFrame) (dc : Decl)
      (args : List Val), (letI : Who := Who.main;
        KeepsPV (Libc.exec (H := Mem) {} m f e dc args : M Libc.Res)))
    {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes)) := by
  intro e he
  letI : Who := Who.main
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  obtain ⟨-, hDA, hSB⟩ := Equiv.Whole.StartLinkLinkedShape.linked_static hp hc hl
  obtain ⟨f, main, start, -, hs, rfl⟩ := StartLinkRel.link_spec hl
  have hdecls : ∀ (d : Nat) (dc : Decl), (Start.linkWith m main start false).decls[d]? = some dc →
      m.decls[d]? = some dc ∨ ∃ op, dc = Start.startDecl op := by
    intro d dc hd
    simp only [Start.linkWith] at hd
    by_cases hlt : d < m.decls.size
    · rw [Array.getElem?_append_left hlt] at hd; exact .inl hd
    · rw [Array.getElem?_append_right (by omega)] at hd
      have hm := Array.mem_of_getElem? hd
      simp only [List.mem_toArray, List.mem_map] at hm
      obtain ⟨op, -, rfl⟩ := hm
      exact .inr ⟨op, rfl⟩
  have hpa : ∀ (d : Nat) (dc : Decl), (Start.linkWith m main start false).decls[d]? = some dc →
      ∀ a ∈ dc.paramAttrs, a = {} :=
    fun d dc hd => (hDA dc (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))).1
  have hXN : ∀ (d : Nat) (dc : Decl) (g : Libc.Fn),
      (Start.linkWith m main start false).decls[d]? = some dc →
      dc.builtin? = some g → ∀ (e : EnvFrame) (args : List Val),
        KeepsPV (Libc.exec {} (Start.linkWith m main start false) g e dc args : M Libc.Res) ∧
          Rets NotExit (Libc.exec {} (Start.linkWith m main start false) g e dc args
            : M Libc.Res) := by
    intro d dc g hd hg e args
    rcases hdecls d dc hd with h | ⟨op, rfl⟩
    · obtain ⟨g', hg', hf4⟩ := declsBuiltin_of_inF6 hp6 hc d dc h
      rw [hg] at hg'; cases hg'
      exact ⟨hF4 _ hf4 e dc args, PlainActs.rets_exec_F4 {} _ hf4 e dc args⟩
    · have : (Start.startDecl op).builtin? = some (.start op) := by cases op <;> rfl
      rw [this] at hg; cases hg
      exact ⟨keepsPV_execStart op args, rets_execStart op args⟩
  exact keepsPV_envStepG _ hSB hpa (fun d dc g hd hg e args => (hXN d dc g hd hg e args).1)
    (fun d dc g hd hg e args => (hXN d dc g hd hg e args).2) e he

/-- **The `envStep` arm at the linked module** (`hE` of `pv_reachLm_of`). -/
theorem keepsPV_envStep_lm {p : Equiv.Fragment.Prog} {m lm : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes)) :=
  keepsPV_envStep_lm_of (fun m _ hf e dc args =>
    letI : Who := Who.main; keepsPV_exec_F4 {} m hf e dc args) hp hc hl

/-- **`StartActNoVa_stmt`**: the linked start activation has no `va_start` area. -/
theorem startActNoVa : StartLinkHideFrame.StartActNoVa_stmt :=
  startActNoVa_of_env keepsPV_envStep_lm

end Equiv.Whole.StartLinkNoVa
