import Equiv.Whole.UBFreeOracleIndepANoFrag
import Equiv.Whole.UBFreeOracleIndepAEnvFacts

/-!
# The environment-frame step keeps `NoFragAt`

`noFragEnvStepCase : NoFragEnvStepCase`, with no hypothesis. The walk is `UBFreeOracleIndepAEnvCase`'s
`envStepCase_of` (`UBFreeOracleIndepAEnvCase.lean:186`), with `NoFragAt A` in place of `InvOwn4`:

* exit processing (`e.exit = some how`) and a started frame keep the memory;
* a built-in's run keeps every byte or writes a non-fragment (`MemKeepsE.bytes`, a `FragKeep`):
  `malloc` (`memKeeps_malloc`: a fresh block, no byte of an existing one changes; on a null result
  the `errno` store, `MemWriteNF`), `free` (`free_run`), `puts`/`putchar` (`nf_stdio`: on an output
  error the `errno` store); `noFragAt_fragKeep` carries `NoFragAt` across;
  the parts around it (`Libc.prelude`, `withLimits`, `builtinResult`, `pending`, `beginExit`) keep
  the memory (`mk_*`).

`envReachFacts_of_reach` (no exit handler at a reached frame) is used for the exit arm.
`ReachNullOk` is not needed: it is only for `malloc`'s result being owned, not for its bytes.
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragFn

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.UBFreeOracleIndepANoFrag

/-- `NoFragAt` moves along `FragKeep` (a changed byte is no fragment). In `UBFreeOracleIndepANoFragFn`'s namespace,
with `FragKeep` (`UBFreeOracleIndepAEnvCase.lean`); the environment step below uses it for the
built-ins' `MemKeepsE`. -/
theorem noFragAt_fragKeep {A : List BlockId} {mm mm' : Mem} (h : NoFragAt A mm)
    (hk : FragKeep mm mm') : NoFragAt A mm' := fun b hb k => by
  rcases hk b k with e | n
  · rw [e]; exact h b hb k
  · exact n

end Equiv.Whole.UBFreeOracleIndepANoFragFn

namespace Equiv.Whole.UBFreeOracleIndepANoFragEnv

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAEnv
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAEnvCase
open Equiv.Whole.UBFreeOracleIndepAEnvFacts Equiv.Whole.UBFreeOracleIndepANoFrag

set_option autoImplicit false

/-- `NoFragAt` moves along `MemKeeps` (every byte is kept). -/
theorem noFragAt_keeps {A : List BlockId} {mm mm' : Mem} (h : NoFragAt A mm)
    (hk : MemKeeps mm mm') : NoFragAt A mm' :=
  fun b hb k => by rw [hk.bytes b k]; exact h b hb k

/-- `NoFragAt` moves along an equal memory. -/
theorem noFragAt_eq {A : List BlockId} {mm mm' : Mem} (h : NoFragAt A mm) (he : mm' = mm) :
    NoFragAt A mm' := he ▸ h

/-- **An F4 built-in's own run keeps frames and live blocks, and writes no fragment**
(`builtinExecKeeps_of`'s arms without the result clause, so with no `ReachNullOk`): `malloc`
(`memKeeps_malloc`, then on a null result the `errno` store), `free` (`free_run`), `puts`/`putchar`
(`nf_stdio`). -/
theorem builtin_memKeeps {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) (e : EnvFrame) (dc : Decl) (fn : Libc.Fn) (as : List Val)
    (s1 : St) (l : List Event) (r : Libc.Res) (s2 : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some fn)
    (h : (haveI : Who := Who.main; (Libc.exec {} m fn e dc as : M Libc.Res)).run o s1 =
      .ret l (.ok r, s2)) :
    MemKeepsE s1.mem s2.mem := by
  letI : Who := Who.main
  obtain ⟨p, file, hs, -, -⟩ := id hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  obtain ⟨fn', hb', hf⟩ := hdb _ _ hd
  rw [hb] at hb'; cases hb'
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hm, hw, rfl⟩ := malloc_run e dc as h
    rcases hw with e1 | ⟨-, hw⟩
    · rw [e1]; exact .of_keeps (memKeeps_malloc hm)
    · exact (MemKeepsE.of_keeps (memKeeps_malloc hm)).trans hw.keepsE
  · exact .of_keeps (free_run e dc as h).1
  · exact (nf_stdio e dc .puts as (.inl rfl) _ _ _ _ _ h).keepsE
  · exact (nf_stdio e dc .putchar as (.inr rfl) _ _ _ _ _ h).keepsE

/-- **`NoFragEnvStepCase`**, proved. -/
theorem noFragEnvStepCase : NoFragEnvStepCase := by
  intro m f args o A hC _ e st s hx hN l y s' hrun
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
    simp only [envReachFacts_of_reach m f args o hC e st s hx] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      exact hN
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
        exact hN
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
        have hK := builtin_memKeeps hC e dc fn as _ _ r s4 hd hb hxr
        have hN5 : NoFragAt A s5.mem := by
          rw [e6]
          refine UBFreeOracleIndepANoFragFn.noFragAt_fragKeep (noFragAt_eq hN ?_) hK.bytes
          simp only [StG.setActs] at e3 ⊢; rw [e3, e1]
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have e7 : s7.mem = s5.mem := (mk_br e dc as v hpa).run hbr
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hr3; cases hr3
          exact noFragAt_eq hN5 (e8.trans e7)
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          have e9 : s'.mem = s8.mem := (mk_beginExit e _).run hr2
          exact noFragAt_eq hN5 (e9.trans e8)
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
          exact noFragAt_eq hN5 e8
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          exact noFragAt_eq hN5 e8

end Equiv.Whole.UBFreeOracleIndepANoFragEnv
