import Equiv.Whole.ArgvStrChainEnv

/-!
# `MallocRoomU`'s discharge: the env-arm invariant's step fact

Case 6's env arm (`ChainF4`) is to carry the conjunct
`e.started = false → e.exit = none → e.sys = none → l = [] ∧ s = s0 ∧ e = envOf c d dc`
: an environment frame that has not acted
yet is the one `init` made, at the call's state. It holds at `init` (`envPending_init`), and is
kept because **an environment frame's step that stays in an environment frame has acted**:
the next frame has `started`, a pending system call (`sys`) or exit processing (`exit`). That is
`envStep_inl_acted` below (every declaration is a built-in, `DeclsBuiltin`).

The cases of `envStep` (`LLVM2Lean/IR/Sem/Env.lean`, `envStep`):
* exit processing (`exitStep`) never stays in an environment frame (`rets_exitStepNL`);
* a built-in that already started steps to itself (`started = true`);
* `Libc.Res.hang`: `started := true`; `Libc.Res.next c`: `sys := some c`; `Libc.Res.exit`:
  `beginExit`, `exit := some _` (`rets_beginExit`); every other result returns (`.inr`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.StartLinkMallocRoomUEnv
open Equiv.Whole.ArgvStrEq
set_option autoImplicit false

/-- **The next environment frame has acted**: it has started, has a pending system call or is in
exit processing. -/
def Acted (y : StepRes) : Prop :=
  ∀ e', y = .inl (.env e') → e'.started = true ∨ e'.sys.isSome = true ∨ e'.exit.isSome = true

section Rets
variable [Who]

/-- **An environment frame's step that stays in an environment frame has acted**
(`DeclsBuiltin`). -/
theorem rets_envStep_acted (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Rets Acted (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how =>
    dsimp only
    refine Equiv.Whole.ArgvStrEq.rets_mono
      (Equiv.Whole.UBFreeOracleIndepARootOff.rets_exitStepNL m e how) fun y hy e' h => ?_
    exact absurd h (hy.1 _)
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
    | some dc =>
      obtain ⟨f, hb, -⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (by intro e' h; cases h; simp_all)
        | exact Rets.pure (by intro e' h; cases h)
        | exact Equiv.Whole.ArgvStrEq.rets_mono
            (Equiv.Whole.UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy e' h => by subst hy; cases h; simp
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))

end Rets

/-- **`rets_envStep_acted` at a run** (`Who.main`, as the chain's `envStep_stack`). -/
theorem envStep_inl_acted {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {e e' : EnvFrame}
    {o : Orc} {s s' : St} {l : List Event}
    (h : (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
      .ret l (.ok (.inl (.env e')), s')) :
    e'.started = true ∨ e'.sys.isSome = true ∨ e'.exit.isSome = true :=
  (haveI : Who := Who.main; rets_envStep_acted {} hdb e) o s l _ s' h e' rfl

/-- **The env-arm conjunct is kept by an environment step** (the shape case 6 needs): after a
step `e → e'` that stays in an environment frame, `e'` is not an unacted frame, so the conjunct's
premise fails at `e'` and the conjunct holds for any `l s s0 c d dc`. -/
theorem fresh_conj_step {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {e e' : EnvFrame}
    {o : Orc} {s s' : St} {l : List Event}
    (h : (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
      .ret l (.ok (.inl (.env e')), s'))
    (P : Prop) : e'.started = false → e'.exit = none → e'.sys = none → P := by
  intro h1 h2 h3
  rcases envStep_inl_acted hdb h with h' | h' | h'
  · rw [h1] at h'; cases h'
  · rw [h3] at h'; cases h'
  · rw [h2] at h'; cases h'

/-- **The conjunct at `init`**: `init`'s frame `envOf c d dc` has not acted, and the conjunct's
conclusion holds at `envPending_init`'s `l = []`, `s = s0`. -/
theorem fresh_conj_init (c : CallTarget) (d : DeclId) (dc : Decl) (s0 : St) :
    (envOf c d dc).started = false → (envOf c d dc).exit = none → (envOf c d dc).sys = none →
      ([] : List Event) = [] ∧ s0 = s0 ∧ envOf c d dc = envOf c d dc :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

/-- `envOf`'s frame has not acted. -/
theorem envOf_fresh (c : CallTarget) (d : DeclId) (dc : Decl) :
    (envOf c d dc).started = false ∧ (envOf c d dc).exit = none ∧ (envOf c d dc).sys = none :=
  ⟨rfl, rfl, rfl⟩

end Equiv.Whole.StartLinkMallocRoomUEnv
