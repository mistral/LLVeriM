import Equiv.Whole.PlainActsWalk
import Equiv.Ops.PlainActsF4Leaves
import Equiv.Whole.ArgvStrAccessFreeEnter

/-!
# `ActsReachU`: the `init`, `fnResume` and `EnvFrame.resume` arms at `PF`

Three of the five fields of `PlainActsWalk.PFArms m`, the `PF` twins of
`ArgvStrAccessFreeEnter`'s `freeInit`, `freeFnResume` and `freeEnvResume`. Each proof follows the
`KeepsFree` one step by step. The two writers of the activations met here are `pushAct` (at an
inert record, `keepsPF_pushAct`) and `popFrame` (a tail, `keepsPF_popFrame`); `setCbLate` rewrites
only `cbLate`, so it keeps `plainB` (`PF_setCbLate`, `PlainActsF4Leaves`). Every other piece fixes `StG.nonHeap`.

Nothing here is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops
open Equiv.Whole.ArgvStrEq (FnsFree DeclsFree fixes_checkAttrs fixes_enterActive
  fixes_releaseCopies fixes_hideFrame fixes_callResult fixes_unwindArgs fixes_unwindCopies
  fixes_vaExit fixes_exitParams_unwind)

/-! ## `EnvFrame.resume` -/

theorem keepsPF_envResume (e : EnvFrame) (r : Ret) :
    (letI : Who := Who.main; KeepsPF (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) := by
  letI : Who := Who.main
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · exact FixesFrom.bind (keepsPF_modify fun s h => by
        rw [PF_iff] at h ⊢; exact h) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.of_fixes (Fixes.pure' _)
    · simp only [wholeMem_mem]
      refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.get')) fun _ => ?_
      refine FixesFrom.bind (KeepsPF.of_afProj ?_) fun _ => ?_
      · af_fixes
      refine FixesFrom.bind (keepsPF_modify fun s h => PF_setCbLate _ h) fun _ => ?_
      refine FixesFrom.bind (KeepsPF.of_afProj ?_) fun _ => ?_
      · af_fixes
      refine FixesFrom.bind (KeepsPF.of_afProj ?_) fun _ => ?_
      · af_fixes
      exact FixesFrom.of_fixes (Fixes.pure' _)
  | unwind p =>
    simp only [EnvFrame.resume]
    refine KeepsPF.of_afProj ?_
    af_fixes

/-! ## `init` -/

section Enter
variable [Who]

theorem keepsPF_initFn (m : Module) (f : FnId) (fn : Func) (args : List Val)
    (hf : m.funcs[f]? = some fn) (hmem : fn.attrs.mem = {}) (hps : ∀ a ∈ fn.paramAttrs, a = {}) :
    KeepsPF (initFn {} m f args : M FnFrame) := by
  have hk : KeepsPF (do
      let args ← List.mapM (fun x => checkAttrs "parameter" x.snd.forEntry x.fst)
            (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)))
      enterActive m f
      pushAct fn.attrs
      let args ← bindRoots ({} : SemCfg) ({} : MemEffects) fn.paramAttrs args
      LHeap.access ‹Who› (CReq.pushFrame ({} : SemCfg) f)
      pure ({ fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args } : FnFrame) : M FnFrame) := by
    refine FixesFrom.bind (KeepsPF.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap ?_)) fun _ => ?_
    · exact Fixes.mapM_list fun _ => fixes_checkAttrs _ _ _
    refine FixesFrom.bind (KeepsPF.of_afProj (fixes_enterActive m f)) fun _ => ?_
    refine FixesFrom.bind (keepsPF_pushAct _ hmem) fun _ => ?_
    refine FixesFrom.bind (keepsPF_bindRoots _ _ _ hps) fun _ => ?_
    exact FixesFrom.bind (KeepsPF.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
  unfold initFn
  simp only [Module.func?, hf, pure_bind, FnAttrs.meet_default]
  rw [hmem]
  split
  · exact hk
  · exact FixesFrom.bind (FixesFrom.of_fixes (Fixes.throw' _)) fun _ => hk

end Enter

theorem keepsPF_init {m : Module} (hF : FnsFree m) (c : CallTarget) (hs : c.site = {}) :
    (letI : Who := Who.main; KeepsPF (IR.init (H := Mem) {} m c : M CallFrame)) := by
  letI : Who := Who.main
  rcases c with ⟨code, args, argTys, site⟩
  simp only at hs
  subst hs
  cases code with
  | fn f =>
    cases hf : m.funcs[f]? with
    | none =>
      simp only [IR.init, Module.func?, hf, throwIllFormed]
      exact keepsPF_throw_bind _ _
    | some fn =>
      obtain ⟨hm, hps, hv⟩ := hF f fn hf
      simp only [IR.init, Module.func?, hf, pure_bind, hv, Bool.false_and, Bool.false_eq_true,
        ite_false]
      exact FixesFrom.bind (keepsPF_initFn m f fn args hf hm hps) fun _ =>
        FixesFrom.of_fixes (Fixes.pure' _)
  | decl d =>
    cases hd : m.decls[d]? with
    | none =>
      simp only [IR.init, Module.decl?, hd, throwIllFormed]
      exact keepsPF_throw_bind _ _
    | some dc =>
      simp only [IR.init, Module.decl?, hd, pure_bind]
      exact FixesFrom.of_fixes (Fixes.pure' _)
  | block b l =>
    simp only [IR.init]
    exact FixesFrom.of_fixes (Fixes.throw' _)

/-! ## `fnResume` -/

section R
variable [Who]

local macro "pk_all" : tactic => `(tactic| repeat' (first
    | exact keepsPF_popFrame
    | exact keepsPF_nh (fixes_releaseCopies _)
    | exact keepsPF_nh (fixes_hideFrame _ _ _)
    | exact keepsPF_nh (fixes_callResult _ _ _ _ _)
    | exact keepsPF_nh (fixes_unwindArgs _ _)
    | exact keepsPF_nh (fixes_unwindCopies _ _)
    | exact keepsPF_nh (fixes_vaExit _)
    | exact keepsPF_nh (fixes_exitParams_unwind _ _ _)
    | exact keepsPF_nh (fixes_ub _)
    | exact keepsPF_throw_bind _ _
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | exact FixesFrom.of_fixes (Fixes.throw' _)
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only)))

theorem keepsPF_fnResume' (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    KeepsPF (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)) := by
  simp only [IR.fnResume, Module.func?]
  refine FixesFrom.bind (keepsPF_nh (fixes_releaseCopies _)) fun _ => ?_
  cases m.funcs[fr.fn]? with
  | none => simp only [throwIllFormed]; exact keepsPF_throw_bind _ _
  | some fn =>
    simp only [pure_bind]
    cases r
    · simp only [hk]; pk_all
    · simp only [hk, padFor, pure_bind]; pk_all

end R

theorem keepsPF_fnResume (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    (letI : Who := Who.main; KeepsPF (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) :=
  letI : Who := Who.main
  keepsPF_fnResume' m fr r hk

end Equiv.Whole.PlainActs
