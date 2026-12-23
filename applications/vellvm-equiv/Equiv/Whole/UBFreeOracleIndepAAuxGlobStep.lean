import Equiv.Whole.UBFreeOracleIndepAAuxGlobLeaves
import Equiv.Whole.UBFreeOracleIndepAAuxGlobMem
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAStack

/-!
# Four of `GlobMemStep`'s five cases

The skeleton (`UBFreeOracleIndepAAuxGlobMem.lean`) proves `GlobMemStep` from five case Props,
one per frame operation. This file proves four of them, against their statements as written there:

| case | memory effect | leaf |
|---|---|---|
| `GlobInitCase` (function) | `pushFrameB` = `pushFrame` then a stack charge | `memGlobKeep_pushFrame`, `memKeeps_charge` |
| `GlobInitCase` (declaration) | none (`decl?` reads) | `memGlobKeep_refl` |
| `GlobEnvStepCase` | exit processing: none (no handler, `handlers_of_reach`); a built-in: `malloc` (fresh block), `free` (`MemKeeps`), `puts`/`putchar` (reads) | `memGlobKeep_malloc`, `memGlobKeep_of_memKeeps` |
| `GlobFnResumeCase` | `hideMem` or none | `memKeeps_hideMem`, `mfix_checkAttrsAll` |
| `GlobEnvResumeCase` | `escapeVal` | `memKeeps_escapeVal` |

`GlobFnStepCase` (the `fnStep` arms) is still open. `globMemStep_of_fnStep` reduces `GlobMemStep` to that one case.

`GlobMemStep` feeds `globStepCase_of`, which is itself a premise of `UBFreeOracleIndepAAux`'s `auxReach_stmt`. So
nothing here uses `auxReach_stmt`, `invOwn4_stmt`, `BuiltinExecKeeps` or `ReachNullOk`. The arms
use only `ReachL` facts that their own inductions prove: `handlers_of_reach` and
`resumeF4_of_reach` (`UBFreeOracleIndepAStack`). They also use `InSetting`'s module facts (`inF4L_of_setting`,
`declAttrsNilL_of_setting`, `DeclsBuiltin`). The `Mem.Wf` premise of the cases is not needed.

* `memGlobKeep_pushFrame_empty`: the `pushFrame` that every function `init` performs keeps
  block 0 live and unowned.
* `not_memGlobKeep_dead`: a step that marks an unowned live block `.dead` breaks `MemGlobKeep`. The
  case conclusions therefore have content.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAReachInit
open Equiv.Whole.UBFreeOracleIndepAReachResume Equiv.Whole.UBFreeOracleIndepAEnv
open Equiv.Whole.UBFreeOracleIndepAEnvCase Equiv.Whole.UBFreeOracleIndepAEnvFacts

set_option autoImplicit false

/-! ## The arms, per operation -/

/-- **`init` keeps the globals' blocks**: a function's frame push (`pushFrameB`) or a
declaration's lookup. -/
theorem globKeep_init {m : Module} (hm : Equiv.Corr.InF4L m) (c : CallTarget) {o : Orc}
    {s s' : St} {l : List Event} {fr : CallFrame}
    (hr : (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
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
          MemGlobKeep s.mem s'.mem := by
        intro o' s0 l0 hr0 hs0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, -, rfl⟩ := h2
        obtain ⟨m1, hpb, hm1, -, -⟩ := initFn_post {} m f fn site hf
          (UBFreeOracleIndepB.paramAttrs_of_InF4L hm hfn) h1
        rw [hs0] at hpb
        rw [hm1]
        exact (memGlobKeep_pushFrame _).trans (memGlobKeep_of_memKeeps (memKeeps_charge hpb))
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
    exact memGlobKeep_refl _
  | block _ _ =>
    unfold IR.init at hr
    cases hr

/-- **`EnvFrame.resume` keeps the globals' blocks**: at most an `escapeVal`. -/
theorem globKeep_envResume (e : EnvFrame) (r : Ret) {o : Orc} {s s' : St} {l : List Event}
    {y : CallFrame ⊕ Ret}
    (hrun : (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
      .ret l (.ok y, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      exact memGlobKeep_refl _
    · rw [SemM.run_pure] at hrun; cases hrun
      exact memGlobKeep_refl _
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      have hs2 : s2 = s := by
        split at h1
        · simp only [unsupported, SemM.run_throw] at h1; cases h1
        · rw [SemM.run_pure] at h1; cases h1; rfl
      subst hs2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [run_memWrite] at h1; cases h1
      rw [SemM.run_pure] at h6; cases h6
      exact memGlobKeep_of_memKeeps (memKeeps_escapeVal _ v)
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

/-- **An F4 built-in's own run keeps the globals' blocks** (`malloc`: a fresh block or none,
then on a null result the `errno` store; `free`: `MemKeeps`; `puts`/`putchar`: reads, and on an
output error the `errno` store; the store keeps the block table and frames, `MemWriteNF`). -/
theorem globKeep_libcExec {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) (e : EnvFrame)
    {dc : Decl} {fn : Libc.Fn} (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some fn)
    (as : List Val) {o : Orc} {s s' : St} {l : List Event} {r : Libc.Res}
    (h : (haveI : Who := Who.main; (Libc.exec {} m fn e dc as : M Libc.Res)).run o s =
      .ret l (.ok r, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
  obtain ⟨fn', hb', hf⟩ := hdb _ _ hd
  rw [hb] at hb'; cases hb'
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hm, hw, -⟩ := malloc_run e dc as h
    rcases hw with e1 | ⟨-, hw⟩
    · rw [e1]; exact memGlobKeep_malloc hm
    · exact (memGlobKeep_malloc hm).trans (memGlobKeep_of_meta hw.meta? hw.frames)
  · exact memGlobKeep_of_memKeeps (free_run e dc as h).1
  · have hw := nf_stdio e dc .puts as (.inl rfl) _ _ _ _ _ h
    exact memGlobKeep_of_meta hw.meta? hw.frames
  · have hw := nf_stdio e dc .putchar as (.inr rfl) _ _ _ _ _ h
    exact memGlobKeep_of_meta hw.meta? hw.frames

/-- **`envStep` keeps the globals' blocks** at a reached environment frame (no exit handler is
registered, `handlers_of_reach`). -/
theorem globKeep_envStep {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {e : EnvFrame} {st : List CallFrame} {s : St}
    (hx : ReachL m f args o (.exec (.env e) st, s)) {l : List Event} {y : StepRes} {s' : St}
    (hrun : (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
      .ret l (.ok y, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
  obtain ⟨p, file, hs, -, -⟩ := id hC
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    have hh : s.atexit.handlers = [] := handlers_of_reach hC hx
    simp only [hh] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      exact memGlobKeep_refl _
  | none =>
    obtain ⟨hp4, h2, hc, h4, h5⟩ := hs
    have hdb : Equiv.Corr.DeclsBuiltin m :=
      Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
    have hat := UBFreeOracleIndepB.declAttrsNilL_of_setting ⟨hp4, h2, hc, h4, h5⟩
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at hrun
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hb, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hpa := (hat dc hmem).1
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hb, hr, pure_bind] at hrun
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        exact memGlobKeep_refl _
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, as, s1, _, h1, hrun⟩ := run_bind_ok_inv hrun
        have e1 : s1.mem = s.mem := (mk_prelude fn e dc).run h1
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have e6 : s5.mem = s4.mem := (mk_exitLimits _).run hel
        have hK := globKeep_libcExec hdb e hd hb as hxr
        have hK5 : MemGlobKeep s.mem s5.mem := by
          rw [e6]; simp only [StG.setActs] at hK; rw [e3, e1] at hK; exact hK
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have e7 : s7.mem = s5.mem := (mk_br e dc as v hpa).run hbr
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hr3; cases hr3
          rw [e8, e7]; exact hK5
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          have e9 : s'.mem = s8.mem := (mk_beginExit e _).run hr2
          rw [e9, e8]; exact hK5
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          rw [e8]; exact hK5
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          rw [e8]; exact hK5

/-- **`fnResume` keeps the globals' blocks** at a reached return into a defined function's frame
(the caller is F4-shaped and the result is a value, `resumeF4_of_reach`): at most `hideMem`. -/
theorem globKeep_fnResume {m : Module} {f0 : FnId} {args0 : M (List Val)} {o : Orc}
    (hS : InSetting m f0 args0 o) {r : Ret} {fr : FnFrame} {st : List CallFrame} {s : St}
    (hR : ReachL m f0 args0 o (.ret r (.fn fr :: st), s)) {l : List Event}
    {y : CallFrame ⊕ Ret} {s' : St}
    (hr : (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
      .ret l (.ok y, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
  obtain ⟨hF, hnu⟩ := UBFreeOracleIndepAStack.resumeF4_of_reach m f0 args0 o hS r fr st s hR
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
          ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 =
            .ret l0 (.ok y, s') →
          MemKeeps s.mem s0.mem → MemGlobKeep s.mem s'.mem := by
        intro s0 l0 g hg hr0 hk0
        obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        have hm1 : s1.mem = s0.mem := (mfix_checkAttrsAll v).run h1
        have hs2 := hg w o s1 l2 y s' h2
        subst hs2
        exact memGlobKeep_of_memKeeps (by rw [hm1]; exact hk0)
      have hg : ∀ (fr' : FnFrame), ∀ (o1 : Orc) (s1 : St) (l1 : List Event)
          (y1 : CallFrame ⊕ Ret) (s2 : St),
          ((pure (Sum.inl (CallFrame.fn fr')) : M (CallFrame ⊕ Ret))).run o1 s1 =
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
          (memKeeps_hideMem s false)
      · exact key _ (fun w o1 s1 l1 y1 s2 h => hg _ o1 s1 l1 y1 s2 h) hr (memKeeps_refl _)

/-! ## `UBFreeOracleIndepAAuxGlobFnStepTerm`'s case Props -/

/-- **`GlobInitCase`**, proved. -/
theorem globInitCase : GlobInitCase :=
  fun _ _ _ _ hC c _ _ _ _ _ _ _ h1 => globKeep_init (inF4L_of_setting hC) c h1

/-- **`GlobEnvStepCase`**, proved. -/
theorem globEnvStepCase : GlobEnvStepCase :=
  fun _ _ _ _ hC _ _ _ hx _ _ _ _ h1 => globKeep_envStep hC hx h1

/-- **`GlobFnResumeCase`**, proved. -/
theorem globFnResumeCase : GlobFnResumeCase :=
  fun _ _ _ _ hC _ _ _ _ hx _ _ _ _ h1 => globKeep_fnResume hC hx h1

/-- **`GlobEnvResumeCase`**, proved. -/
theorem globEnvResumeCase : GlobEnvResumeCase :=
  fun _ _ _ _ _ r e _ _ _ _ _ _ _ h1 => globKeep_envResume e r h1

/-- **`GlobMemStep` from its `fnStep` case alone**: `UBFreeOracleIndepAAuxGlobMem`'s `globMemStep_of` with the
other four cases discharged. -/
theorem globMemStep_of_fnStep (hF : GlobFnStepCase) : GlobMemStep :=
  globMemStep_of globInitCase hF globEnvStepCase globFnResumeCase globEnvResumeCase

/-! ## Rule 6

Instance: the memory effect of a function `init` (`pushFrame`, here on `Mem.empty` with block 0
live and unowned) keeps `MemGlobKeep`. Mutation: a memory step that marks an unowned live block
`.dead` breaks `MemGlobKeep`. The case Props' conclusion is therefore not vacuous: it excludes a
step that ends a global's block. -/

theorem memGlobKeep_pushFrame_empty : MemGlobKeep Mem.empty Mem.empty.pushFrame ∧
    BlkLive Mem.empty.pushFrame 0 ∧ ∀ fr ∈ Mem.empty.pushFrame.frames, (0 : BlockId) ∉ fr.blks :=
  let h := memGlobKeep_pushFrame Mem.empty 0 blkLive_empty_zero (by simp [Mem.empty])
  ⟨memGlobKeep_pushFrame _, h.1, h.2⟩

theorem not_memGlobKeep_dead : ¬ MemGlobKeep Mem.empty (Mem.empty.setLive 0 .dead) := by
  intro h
  obtain ⟨⟨k, hk, hd⟩, -⟩ := h 0 blkLive_empty_zero (by simp [Mem.empty])
  rw [UBFreeOracleIndepAPop.meta?_setLive] at hk
  simp [Mem.empty, Mem.meta?] at hk
  subst hk
  exact hd rfl

end Equiv.Whole.UBFreeOracleIndepAAux
