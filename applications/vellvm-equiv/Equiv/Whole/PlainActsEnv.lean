import Equiv.Whole.PlainActsWalk
import Equiv.Ops.PlainActsF4Leaves
import Equiv.Whole.ArgvStrAccessFreeEnv

/-!
# `ActsReachU`: the `envStep` arm at `PF`

The `envStep` field of `PlainActsWalk.PFArms m`, the `PF` twin of `ArgvStrAccessFreeEnv`'s
`keepsFree_envStep`. Every piece is the same as there, with the `PF` leaves of
`PlainActsF4Leaves` (`keepsPF_withLimits`, `keepsPF_exec_F4`), except `beginExit`: its
`Act.pushExt` pushes an activation with `ext := some L` when the limits restrict something, which is
not plain. At F4 it is unreachable: none of F4's builtins (`malloc`, `free`, `puts`, `putchar`)
returns `Libc.Res.exit` (`rets_exec_F4`), so the `.exit` branch of `envStep`'s match is never taken
(`FixesFrom.bind_of`: a bind's continuation only at the values the first part returns).

Nothing here is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops
open Equiv.Whole.ArgvStrEq (af_exitStep nh_prelude he_readwrite declsBuiltin_of_inF6
  declParamAttrs_of_inF6)

/-- **A bind keeps `f`'s value** when its first part does and its continuation does at every value
the first part returns. -/
theorem FixesFrom.bind_of {ε σ E α β γ : Type} {f : σ → γ} {v : γ} {x : SemM ε σ E α}
    {g : α → SemM ε σ E β} {Q : α → Prop} (hx : FixesFrom f v x) (hq : Rets Q x)
    (hg : ∀ a, Q a → FixesFrom f v (g a)) : FixesFrom f v (x >>= g) := by
  intro o s l r s' hv h
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; exact hx o s l₁ _ s₁ hv hr
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hg a (hq o s l₁ a s₁ hr) o s₁ l₂ r s' (hx o s l₁ _ s₁ hv hr) h₂

/-- A builtin's result that does not begin exit processing. -/
def NotExit : Libc.Res → Prop
  | .exit _ => False
  | _ => True

/-- **A bind on a builtin's result that never begins exit processing** keeps `PF` from its
continuation at the other results. -/
theorem keepsPF_bind_res {β : Type} {x : M Libc.Res} {g : Libc.Res → M β} (hx : KeepsPF x)
    (hr : Rets NotExit x) (hret : ∀ v, KeepsPF (g (.ret v))) (htrap : KeepsPF (g .trap))
    (hhang : KeepsPF (g .hang)) (hnext : ∀ c, KeepsPF (g (.next c))) : KeepsPF (x >>= g) :=
  FixesFrom.bind_of hx hr fun r h => by
    rcases r with v | c | _ | _ | c
    · exact hret v
    · exact (show False from h).elim
    · exact htrap
    · exact hhang
    · exact hnext c

section
variable [Who]

omit [Who] in
theorem rets_outEnd (e : EnvFrame) :
    Rets (fun o => ∀ r, o = some r → NotExit r) (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?
  refine Rets.bind fun _ => ?_
  split
  · exact Rets.pure fun r h => by cases h; trivial
  · exact Rets.pure fun r h => by cases h; trivial
  · exact Rets.pure fun r h => by cases h
theorem rets_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  match args with
  | [n] => exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial
  | [] => exact Rets.throw _
  | _ :: _ :: _ => exact Rets.throw _
theorem rets_free (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  match args with
  | [n] => exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial
  | [] => exact Rets.throw _
  | _ :: _ :: _ => exact Rets.throw _
theorem rets_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  match args with
  | [n] =>
    refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of (rets_outEnd e) fun o ho => ?_
    cases o with
    | some r => exact Rets.pure (ho r rfl)
    | none =>
      dsimp only
      refine Rets.bind fun w => ?_
      cases w with
      | ok _ => exact Rets.pure trivial
      | error _ => exact Rets.bind fun _ => Rets.pure trivial
  | [] => exact Rets.throw _
  | _ :: _ :: _ => exact Rets.throw _
theorem rets_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  match args with
  | [n] =>
    refine Rets.bind fun _ => Rets.bind_of (rets_outEnd e) fun o ho => ?_
    cases o with
    | some r => exact Rets.pure (ho r rfl)
    | none =>
      dsimp only
      refine Rets.bind fun w => ?_
      cases w with
      | ok _ => exact Rets.pure trivial
      | error _ => exact Rets.bind fun _ => Rets.pure trivial
  | [] => exact Rets.throw _
  | _ :: _ :: _ => exact Rets.throw _

theorem rets_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact rets_malloc cfg e dc args
  · exact rets_free cfg e dc args
  · exact rets_puts cfg e dc args
  · exact rets_putchar cfg e dc args

theorem rets_withLimits_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    Rets NotExit (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res) := by
  unfold withLimits
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of (rets_exec_F4 cfg m hf e dc args)
    fun r hr => Rets.bind fun _ => Rets.pure hr

theorem keepsPF_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : KeepsPF (builtinResult e dc args v : M Val) := by
  refine KeepsPF.of_afProj ?_
  unfold builtinResult; rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]; af_fixes

theorem keepsPF_envStep' (m : Module) (hdb : Equiv.Corr.DeclsBuiltin m)
    (hpa : ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {})
    (e : EnvFrame) (he : e.attrs.mem = {}) :
    KeepsPF (envStep {} m e : M StepRes) := by
  unfold envStep
  cases hx : e.exit with
  | some how =>
    exact KeepsPF.of_afProj (af_exitStep m e how)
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
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have hp := hpa _ _ hd
      have this : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      have hW := fun args => keepsPF_withLimits (stays := Libc.Res.endsRun) e (he_readwrite he)
        (keepsPF_exec_F4 {} m hf e dc args)
      have hR := fun args => rets_withLimits_exec_F4 {} m hf e dc args
      have hP := KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (nh_prelude f e dc))
      repeat' (first
        | with_reducible exact hP
        | with_reducible refine keepsPF_bind_res (hW _) (hR _) (fun _ => ?_) ?_ ?_ (fun _ => ?_)
        | with_reducible exact keepsPF_builtinResult _ _ _ _ hp
        | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
        | split
        | (dsimp only; done)
        | (refine KeepsPF.of_afProj ?_; af_fixes; done))

end

/-- **The `envStep` arm of `PFArms` at F4.** -/
theorem keepsPF_envStep {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (e : EnvFrame) (he : e.attrs.mem = {}) :
    (letI : Who := Who.main; KeepsPF (IR.envStep (H := Mem) {} m e : M StepRes)) :=
  letI : Who := Who.main
  have hp6 := hp.inF5.inF6
  keepsPF_envStep' m (declsBuiltin_of_inF6 hp6 hc) (declParamAttrs_of_inF6 hp6 hc) e he

end Equiv.Whole.PlainActs
