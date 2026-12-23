import Equiv.Whole.UBFreeOracleIndepANoFragFn
import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.UBFreeOracleIndepAReachResume
import Equiv.Whole.UBFreeOracleIndepAStack

/-!
# `NoFragReach`: the init and resume cases

This file proves the three cases that `UBFreeOracleIndepANoFragFn.noFragReach_of_open` still took
as premises (`UBFreeOracleIndepANoFrag.lean`). The walks are the ones of `InvOwn4`'s cases
(`UBFreeOracleIndepAReachInit.initCase`, `UBFreeOracleIndepAReachResume.fnResumeCase_of`,
`UBFreeOracleIndepAEnvCase.envResumeCase`), with `NoFragAt A` in place of `InvOwn4`:

| case | memory written | lemma |
|---|---|---|
| `init`, definition (`initFn`) | `pushFrameB` = `pushFrame` (contents unchanged), then `charge` (`MemKeeps`) | `initFn_post`, `memKeeps_charge` |
| `init`, declaration | none (`decl?` is a lookup) | none |
| `fnResume`, F4 caller, `.ret v` | `hideFrame` (`MemKeeps`), `callResult` = `applyPoison {}` (reads only) | `memKeeps_hideMem`, `mfix_checkAttrsAll` |
| `EnvFrame.resume`, `.ret v` | `modify` (not the memory) or `escapeVal` (`MemKeeps`) | `memKeeps_escapeVal` |
| `EnvFrame.resume`, `.unwind` | none | none |

* `noFragInitCase : NoFragInitCase`, outright. The `init` of a definition allocates no block
  (F4's parameters are attribute-free, so `bindRoots` makes no `byval` copy), and the first
  `alloca` is a `fnStep` arm, already covered by `noFragAt_alloca`.
* `noFragFnResumeCase_of : ResumeF4Stmt → NoFragFnResumeCase`. It needs the reach invariant
  `UBFreeOracleIndepAReachResume.ResumeF4Stmt` (the suspended caller is `FrameF4`, and the result is
  not an unwind), as `fnResumeCase_of` does. Without it, `fnResume`'s `unwind` arm
  (`unwindArgs`, `exitParams`) and a `byval` `releaseCopies` would have to be walked.
* `noFragEnvResumeCase : NoFragEnvResumeCase`, outright. `EnvFrame.resume` writes no bytes: a
  memset or memcpy in the environment is an `envStep` built-in (`noFragEnvStepCase`), and the resume
  only hands the result back.
* `noFragReach_of_cases'`: `NoFragReach` from the reach invariants and the named `NoFragIntrCase`,
  with `noFragReach_of_open`'s `hI`/`hR`/`hER` discharged.
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragResume

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole FVM.SemM
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAReachInit
open Equiv.Whole.UBFreeOracleIndepANoFrag Equiv.Whole.UBFreeOracleIndepANoFragEnv
open Equiv.Whole.UBFreeOracleIndepANoFragFn

set_option autoImplicit false

/-- `Mem.pushFrame` keeps every byte (it only pushes a frame record). -/
theorem noFragAt_pushFrame {A : List BlockId} {mm : Mem} (h : NoFragAt A mm) :
    NoFragAt A mm.pushFrame := h

/-! ## `init` -/

/-- **`NoFragInitCase`**: starting a call keeps `NoFragAt A`. -/
theorem noFragInitCase : NoFragInitCase := by
  intro m f0 args0 o A hS _ c st s _ hN l fr s' hr
  letI : Who := Who.main
  have hm := inF4L_of_setting hS
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init at hr
    dsimp only at hr
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf] at hr
      obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
      cases h1
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, UBFreeOracleIndepB.varargs_of_InF4L hm hfn,
        Bool.false_eq_true, ite_false] at hr
      have key : ∀ {o' : Orc} {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m f args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o' s0 = .ret l0 (.ok fr, s') → s0.mem = s.mem →
          NoFragAt A s'.mem := by
        intro o' s0 l0 hr0 hs0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, rfl, rfl⟩ := h2
        obtain ⟨m1, hpb, hm1, -, -⟩ := initFn_post {} m f fn site hf
          (UBFreeOracleIndepB.paramAttrs_of_InF4L hm hfn) h1
        rw [hs0] at hpb
        rw [hm1]
        exact noFragAt_keeps (noFragAt_pushFrame hN) (memKeeps_charge hpb)
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
        cases h1
      · exact key hr rfl
  | decl d =>
    unfold IR.init at hr
    dsimp only at hr
    obtain ⟨l1, dc, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    have hs1 : s1 = s := by
      unfold Module.decl? at h1
      split at h1
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h1
        exact h1.2.2.symm
      · cases h1
    subst hs1
    exact hN
  | block _ _ =>
    unfold IR.init at hr
    cases hr

/-! ## `fnResume` -/

/-- **`NoFragFnResumeCase` from `ResumeF4Stmt`**: a value returned into an F4-shaped caller keeps
`NoFragAt A` (`hideFrame` keeps every byte, the result check only reads). -/
theorem noFragFnResumeCase_of (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt) :
    NoFragFnResumeCase := by
  intro m f0 args0 o A hS _ r fr st s hR hN l y s' hr
  letI : Who := Who.main
  obtain ⟨hF, hnu⟩ := hSusp m f0 args0 o hS r fr st s hR
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hm := inF4L_of_setting hS
  unfold fnResume at hr
  rw [hcc, releaseCopies_zero, pure_bind] at hr
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf] at hr
    obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
    cases h1
  | some fn =>
    rw [func?_of hf, pure_bind] at hr
    cases r with
    | unwind e => exact absurd rfl (hnu e)
    | ret v =>
      dsimp only at hr
      rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk'] at hr
      have key : ∀ {s0 : St} {l0 : List Event} (g : Val → M (CallFrame ⊕ Ret)),
          (∀ w o1 s1 l1 y1 s2, (g w).run o1 s1 = .ret l1 (.ok y1, s2) → s2 = s1) →
          ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 = .ret l0 (.ok y, s') →
          MemKeeps s.mem s0.mem → NoFragAt A s'.mem := by
        intro s0 l0 g hg hr0 hk0
        obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        have hm1 : s1.mem = s0.mem := (UBFreeOracleIndepAReachResume.mfix_checkAttrsAll v).run h1
        have hs2 := hg w o s1 l2 y s' h2
        subst hs2
        exact noFragAt_eq (noFragAt_keeps hN hk0) hm1
      have hg : ∀ (fr' : FnFrame) (o1 : Orc) (s1 : St) (l1 : List Event) (y1 : CallFrame ⊕ Ret)
          (s2 : St), ((pure (Sum.inl (CallFrame.fn fr')) : M (CallFrame ⊕ Ret))).run o1 s1 =
            .ret l1 (.ok y1, s2) → s2 = s1 := by
        intro fr' o1 s1 l1 y1 s2 h2
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        exact h2.2.2.symm
      have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
        List.all_eq_true.mpr fun a ha => by
          rw [UBFreeOracleIndepB.paramAttrs_of_InF4L hm (Array.mem_of_getElem? hf) a ha]; rfl
      simp only at hr
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        rw [Equiv.Sim.L.run_hideFrame hbv] at h1
        simp only [T.ret.injEq, Prod.mk.injEq] at h1
        obtain ⟨-, -, rfl⟩ := h1
        exact key _ (fun w o1 s1 l1 y1 s2 h => hg _ o1 s1 l1 y1 s2 h) h2
          (UBFreeOracleIndepAReachResume.memKeeps_hideMem s false)
      · exact key _ (fun w o1 s1 l1 y1 s2 h => hg _ o1 s1 l1 y1 s2 h) hr (memKeeps_refl _)

/-! ## `EnvFrame.resume` -/

/-- **`NoFragEnvResumeCase`**: `EnvFrame.resume`'s arms write no byte (the start frame records the
entry function's result, a frame in exit processing is unchanged, a callback's result escapes by
`escapeVal`, an unwind passes). -/
theorem noFragEnvResumeCase : NoFragEnvResumeCase := by
  intro m f args o A _ _ r e st s _ hN l y s' hrun
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [IR.run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      exact hN
    · rw [SemM.run_pure] at hrun; cases hrun
      exact hN
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [IR.run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      have hs2 : s2 = s := by
        split at h1
        · simp only [unsupported, SemM.run_throw] at h1; cases h1
        · rw [SemM.run_pure] at h1; cases h1; rfl
      subst hs2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      rw [IR.run_modify] at h1; cases h1
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      rw [IR.run_modify] at h1; cases h1
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [IR.run_memWrite] at h1; cases h1
      rw [SemM.run_pure] at h6; cases h6
      exact noFragAt_keeps hN (UBFreeOracleIndepAEnv.memKeeps_escapeVal _ v)
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

/-! ## The assembly -/

/-- **`NoFragReach`, final form**: from the reach invariants (`invOwn4_stmt`, `auxReach_stmt`,
`BeginCallOwnCase`, `EnvAvoidReach`, `AddrsReach`, `ResumeF4Stmt`) and the named `NoFragIntrCase`;
`noFragReach_of_open`'s `hI`, `hR` and `hER` are discharged here. -/
theorem noFragReach_of_cases' (hInv : invOwn4_stmt) (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hEA : UBFreeOracleIndepAStepMem.EnvAvoidReach)
    (hAA : UBFreeOracleIndepAStepMem.AddrsReach) (hIntr : NoFragIntrCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt) :
    UBFreeOracleIndepAStepMem.NoFragReach :=
  noFragReach_of_open hInv hAux hBC hEA hAA hIntr noFragInitCase (noFragFnResumeCase_of hSusp)
    noFragEnvResumeCase

/-- **`NoFragReach`, exported form**: `noFragReach_of_cases'` with `ResumeF4Stmt` filled by `UBFreeOracleIndepAStack`'s
`UBFreeOracleIndepAStack.resumeF4_of_reach`. The premises left are the reach invariants
`invOwn4_stmt`, `auxReach_stmt`, `BeginCallOwnCase` (wired at AFinal), `EnvAvoidReach`, `AddrsReach`
and the named `NoFragIntrCase`. -/
theorem noFragReach_of (hInv : invOwn4_stmt) (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hEA : UBFreeOracleIndepAStepMem.EnvAvoidReach)
    (hAA : UBFreeOracleIndepAStepMem.AddrsReach) (hIntr : NoFragIntrCase) :
    UBFreeOracleIndepAStepMem.NoFragReach :=
  noFragReach_of_cases' hInv hAux hBC hEA hAA hIntr UBFreeOracleIndepAStack.resumeF4_of_reach

end Equiv.Whole.UBFreeOracleIndepANoFragResume
