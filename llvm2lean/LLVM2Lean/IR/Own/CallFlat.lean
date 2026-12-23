import LLVM2Lean.IR.Spec.Block

/-!
# A call instruction flattened out of the block monad

`llvm_lvcgen` walks programs of `M`; a block body is a program of the block monad `BMl`
(`ExceptT` over `M`, a jump an exception), which `llvm_bm_flat` rewrites into a program of `M`
before the walk (`IR/Own/VCGen.lean`). A `call` instruction (`stepI` on `.call`) matches twice on
the results of lifted steps (the callee resolved or an intrinsic's value, then the callee's return
or unwinding), and `ExceptT.run` does not pass a `match` by rewriting: unfolded as it is, the run
of the block's rest stays inside the exception layer, which the walk cannot enter.

`run_stepI_call` states the run of a literal call instruction as a program of `M` whose two
`match`es are over `M`'s results, each branch the run of the block's rest (`k v`) or the
function's result: the begin of the call (`beginCall`), a `tail` call's hide of the caller's
frame, the callee's return attributes, the call itself (`call`), the resumption (`resumeI`), then
the rest. `stepI_call_mk` states the same program wrapped back into the block monad
(`ExceptT.mk`), so that it can replace a call's `stepI` wherever the call sits in its block, before
the instructions before it are unfolded; the run reaching it unwraps it (`ExceptT.run_mk`), and the
rest is flattened inside the branches as any block's rest is (`llvm_bm_flat`).
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

section
variable {w : Who}

/-- A lifted step followed by the rest of the block: the step, then the rest's run
(`run_liftM_bind` of `IR/Own/VCGen.lean`, which imports this module). -/
private theorem run_lift_bind {α β : Type} (x : M α) (f : α → BMl β) :
    ExceptT.run (liftM x >>= f : BMl β) = x >>= fun a => (f a).run :=
  ExceptT.run_bind_lift x f

/-- **A call instruction's run, out of the block monad**: the begin of the call, then, for a
callee that is not an intrinsic, the hide of the caller's frame around a `tail` call, the
callee's return attributes, the call, its resumption, and the run of the block's rest on the
call's value (or the function's result, when the callee unwinds). -/
theorem run_stepI_call (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (callee : Callee) (fty : FnTy)
    (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd)
    (cc : Option CallConv) :
    ExceptT.run (stepI cfg m call f fn l ρ k (.call ⟨callee, fty, args, attrs, ra, tk, md, cc⟩)) =
      (beginCall cfg m fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ >>= fun x =>
        match x with
        | .inr v => (k v).run
        | .inl ⟨code, vs, tys, site⟩ =>
          (if (tk == .tail || tk == .musttail) = true then hideFrame fn ρ true
            else (pure () : M Unit)) >>= fun _ =>
          CallTarget.retAttrs m ⟨code, vs, tys, site⟩ >>= fun cra =>
          call ⟨code, vs, tys, site⟩ >>= fun r =>
          resumeI fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cra vs
            (CalleeLate.of m vs ra.noalias code)
            (tk == .tail || tk == .musttail)
            (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg) r >>= fun y =>
          match y with
          | .inl v => (k v).run
          | .inr r => pure (.ok r)) := by
  simp only [stepI]
  rw [run_lift_bind]
  congr 1; funext x
  rcases x with ⟨code, vs, tys, site⟩ | v
  · cases (tk == .tail || tk == .musttail) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, run_lift_bind] <;> rfl
  · rfl

/-- **A call instruction, anywhere in its block**: its `stepI` is the wrapping (`ExceptT.mk`) of the
program of `M` of `run_stepI_call`. -/
theorem stepI_call_mk (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (callee : Callee) (fty : FnTy)
    (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd)
    (cc : Option CallConv) :
    stepI cfg m call f fn l ρ k (.call ⟨callee, fty, args, attrs, ra, tk, md, cc⟩) =
      ExceptT.mk (beginCall cfg m fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ >>= fun x =>
        match x with
        | .inr v => (k v).run
        | .inl ⟨code, vs, tys, site⟩ =>
          (if (tk == .tail || tk == .musttail) = true then hideFrame fn ρ true
            else (pure () : M Unit)) >>= fun _ =>
          CallTarget.retAttrs m ⟨code, vs, tys, site⟩ >>= fun cra =>
          call ⟨code, vs, tys, site⟩ >>= fun r =>
          resumeI fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cra vs
            (CalleeLate.of m vs ra.noalias code)
            (tk == .tail || tk == .musttail)
            (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg) r >>= fun y =>
          match y with
          | .inl v => (k v).run
          | .inr r => pure (.ok r)) :=
  congrArg ExceptT.mk (run_stepI_call cfg m call f fn l ρ k callee fty args attrs ra tk md cc)

end

end LLVM2Lean.IR.Own
