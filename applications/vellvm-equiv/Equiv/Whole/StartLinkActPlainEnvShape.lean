import Equiv.Whole.StartLinkActPlainArms

/-!
# `EnvNF`'s (d4): the shape of a built-in environment step's result

An environment step at
`lm` of a frame `e` that is not in exit processing (`e.exit = none`) and whose declaration has a
built-in (`dc.builtin? = some f`) returns neither a function frame (`.inl (.fn _)`) nor a call
(`.inr (.inr _)`): every return of `envStep`'s built-in branch is `.inr (.inl (.ret _))`,
`.inl (.env _)` (`started`, `hang`, `next`) or `beginExit`'s, which is `.inl (.env _)` too
(`rets_beginExit_env`).

The proof unfolds `envStep` and walks it with `Rets.bind`/`Rets.pure`/`Rets.throw` and `split`,
as `rets_execStart` (`StartLinkActPlainArms`) does. No premise beyond the statement's;
no sorry; axioms std-3.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainEnvShape

/-- The shape of `rets_envStep_shape`: no function frame, no call. -/
abbrev EnvShape (y : StepRes) : Prop := (∀ fr, y ≠ .inl (.fn fr)) ∧ ∀ c fr, y ≠ .inr (.inr (c, fr))

theorem envShape_env (e : EnvFrame) : EnvShape (.inl (.env e)) :=
  ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem envShape_ret (v : Val) : EnvShape (.inr (.inl (.ret v))) :=
  ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **`beginExit` returns an environment frame.** -/
theorem rets_beginExit_env (e : EnvFrame) (how : EnvExit) :
    (letI : Who := Who.main
     Rets EnvShape (beginExit (H := Mem) e how : M StepRes)) := by
  letI : Who := Who.main
  unfold beginExit
  repeat' (first
    | exact Rets.pure (envShape_env _)
    | exact Rets.throw _
    | (unfold ub; exact Rets.throw _)
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only))

/-- **(d4) A built-in environment step returns neither a function frame nor a call.** -/
theorem rets_envStep_shape (lm : Module) (e : EnvFrame) (dc : Decl) (f : Libc.Fn)
    (he : e.exit = none) (hd : lm.decls[e.decl]? = some dc) (hb : dc.builtin? = some f) :
    (letI : Who := Who.main
     Rets (fun y : StepRes => (∀ fr, y ≠ .inl (.fn fr)) ∧ ∀ c fr, y ≠ .inr (.inr (c, fr)))
      (IR.envStep (H := Mem) {} lm e : M StepRes)) := by
  letI : Who := Who.main
  show Rets EnvShape _
  unfold envStep
  rw [he]
  dsimp only
  have hdc : lm.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
  rw [hdc, pure_bind, hb]
  dsimp only
  repeat' (first
    | exact Rets.pure (envShape_env _)
    | exact Rets.pure (envShape_ret _)
    | exact rets_beginExit_env _ _
    | exact Rets.throw _
    | (unfold ub; exact Rets.throw _)
    | (unfold unsupported; exact Rets.throw _)
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only))

end Equiv.Whole.StartLinkActPlainEnvShape
