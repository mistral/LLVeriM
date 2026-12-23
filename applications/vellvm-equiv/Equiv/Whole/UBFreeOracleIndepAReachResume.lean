import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.UBFreeOracleIndepBResume

/-!
# `UBFreeOracleIndepAReachResume`: the `FnResumeCase` of `invOwn4_of_reach`

`UBFreeOracleIndepAReach.invOwn4_of_reach` proves `InvOwn4` along `ReachL` from six case lemmas.
This file proves **`FnResumeCase`**, the `.ret r (.fn fr :: st)` arm: `fnResume m fr r`
(`IR/Sem/Step.lean:1334`) keeps `InvOwn4` in the F4 setting, given the named hypothesis
`ResumeF4Stmt` (the caller is F4-shaped and `r` is a value).

| step of `fnResume` | F4 (`FrameF4 fr`, `r = .ret v`) | how `InvOwn4` is kept |
|---|---|---|
| `releaseCopies fr.copyCharge` | `copyCharge = 0`: `pure ()` | nothing written |
| `m.func? fr.fn` | a lookup | no `.ok` run if missing |
| `if fr.tail then hideFrame fn ρ false` | no `byval` parameter (`paramAttrs_of_InF4L`) | `memKeeps_hideMem` (`St.hideMem` = `setFrameHidden` + `setNoModRef`) |
| `callResult` | `R.callResult_plain`: `checkAttrsAll [{}, {}] {}` = 3 × `applyPoison {}` | reads only (`mfix_checkAttrsAll`); result `BlkSub` of `v` (`rets_checkAttrsAll`) |
| `fr.k = .inst`: `.inl (.fn {fr with env := ρ.push w, callArgs := [] ..})` | not `invoke` | `invOwn4_resume` |
| `.unwind e` arm | excluded by `ResumeF4Stmt` | none |

`ResumeF4Stmt` is stated over `ReachL`, not as a property of every frame, so that it says only what
the run reaches. It is a separate invariant (every function frame on the machine stack is
`FrameF4`, and no unwind is produced), whose proof is a second `ReachL` induction: `UBFreeOracleIndepAStack`'s
`UBFreeOracleIndepAStack.resumeF4_of_reach : ResumeF4Stmt` (`StackOkL`). Its sources: the suspended
frame's `FrameF4` comes from `UBFreeOracleIndepAStack`'s `rets_fnStep` (`site_of_callL4`,
`copyCharge_zero`, the empty `retAttrs`/`CalleeLate` of F4, as `UBFreeOracleIndepBFnStep`
derives for an F4 call), and frames built by `initFn`, `takeJump` or `fnResume` are
`FrameF4.of_default`. No unwind: F4 has no `invoke`/`resume` terminator (`termL4`), so no `leave …
(.unwind e)`; under `DeclsBuiltin` an environment frame runs only the built-in arm, which never
takes `Eh.exec`'s `.error` arm (`Env.lean:177`) (`rets_envStep`); and `fnResume`/`EnvFrame.resume`
of a non-unwind return `.inl` (`rets_fnResume`, `rets_envResume`).

The corpus instance of `fnResumeCase_of`'s hypothesis at a reached configuration is the final
`invOwn4_stmt` instance, since `ReachL` has no corpus run yet; here the frame condition has its
rule-6 pair (below).

* `fnResumeCase_of : ResumeF4Stmt → FnResumeCase`, no `sorry`.
* Rule 6 for `ResumeF4Stmt`'s frame condition: `frameF4_frD`, a frame with
  `fnStep`'s default call fields is `FrameF4`; `not_frameF4_invoke`, the same frame suspended at an
  `invoke` is not, so `ResumeF4Stmt` excludes the `takeJump` arm.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReachResume
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAReachInit
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)
set_option autoImplicit false

/-- **The suspended frame of a reached return is F4-shaped, and the result is a value** (named
hypothesis, not proved here). At every configuration `.ret r (.fn fr :: st)` that `ReachL` reaches in
`invOwn4_stmt`'s setting, the caller `fr` has `UBFreeOracleIndepB.FrameF4` (not an `invoke`, a call
site without attributes or metadata, no `byval` copy charged, empty callee return/late attributes;
this is what `fnStep` stores for an F4 call, `callL4 false`) and `r` is not an unwind (F4 has no
`invoke`, `resume` or unwinding built-in). Its proof is a second induction on `ReachL` (each frame on
the machine stack is F4-shaped, as (B)'s `CFAvoid` carries for its run): `UBFreeOracleIndepAStack`'s
`resumeF4_of_reach`. -/
def ResumeF4Stmt : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      FrameF4 fr ∧ ∀ e, r ≠ .unwind e

/-- `BlkSub` composes. -/
theorem blkSub_trans {u v w : Val} (h1 : BlkSub u v) (h2 : BlkSub v w) : BlkSub u w :=
  fun mm d h => h2 mm d (h1 mm d h)

/-- `setNoModRef` (`Mem.lean:1921`) changes only `noModRef` marks. -/
theorem memKeeps_setNoModRef : ∀ (bs : List BlockId) (mm : Mem) (v : Bool),
    MemKeeps mm (mm.setNoModRef bs v)
  | [], mm, _ => memKeeps_refl mm
  | b :: bs, mm, v => by
    unfold Mem.setNoModRef
    rw [List.foldl_cons]
    exact (memKeeps_modifyMeta mm b (fun k => { k with noModRef := v }) fun _ => rfl).trans
      (memKeeps_setNoModRef bs _ v)

/-- Hiding or revealing the top frame (`St.hideMem`: `setFrameHidden`, then `setNoModRef`) keeps
frames, liveness and bytes. -/
theorem memKeeps_hideMem (s : St) (h : Bool) : MemKeeps s.mem (s.hideMem h) := by
  unfold St.hideMem
  exact (memKeeps_setFrameHidden s.mem h).trans (memKeeps_setNoModRef _ _ h)

section
variable [Who]

/-- `applyPoison {}` keeps a value or poisons its pointer leaves, lane by lane. -/
theorem rets_applyPoison (v : Val) : Rets (BlkSub v) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind_of (rets_mapM_idx rets_applyLeaf vs) fun ws hws => Rets.pure (blkSub_vec hws)
  | _ => simp only [ValMd.applyPoison]; exact rets_applyLeaf _

/-- `applyPoison {}` only reads memory. -/
theorem mfix_applyPoison (v : Val) : Fixes (StG.mem (H := Mem)) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Fixes.bind (Fixes.mapM_list (g := fun v => (ValMd.applyLeaf {} v : M Val)) mfix_applyLeaf)
      fun _ => Fixes.pure' _
  | _ => simp only [ValMd.applyPoison]; exact mfix_applyLeaf _

/-- The F4 call result check (`checkAttrsAll` at `[{}, {}]` and `{}`) returns a `BlkSub` of the
callee's value. -/
theorem rets_checkAttrsAll (v : Val) :
    Rets (BlkSub v) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Rets.bind_of (rets_applyPoison v) fun a ha => Rets.bind_of (rets_applyPoison a) fun b hb =>
    fun o s l c s' h => blkSub_trans ha (blkSub_trans hb (rets_applyPoison b o s l c s' h))

/-- The F4 call result check writes no memory. -/
theorem mfix_checkAttrsAll (v : Val) :
    Fixes (StG.mem (H := Mem)) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Fixes.bind (mfix_applyPoison v) fun a => Fixes.bind (mfix_applyPoison a) fun b =>
    mfix_applyPoison b

end


/-- **`FnResumeCase` from `ResumeF4Stmt`**: a value returned into an F4-shaped caller keeps
`InvOwn4`. -/
theorem fnResumeCase_of (hSusp : ResumeF4Stmt) : FnResumeCase := by
  intro m f0 args0 o hS r fr st s hR h l y s' hr x' hx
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
          (∀ w o1 s1 l1 y1 s2, (g w).run o1 s1 = .ret l1 (.ok y1, s2) → s2 = s1 ∧
            ∃ fr' : FnFrame, y1 = .inl (.fn fr') ∧ fr'.env = fr.env.push w ∧ fr'.callArgs = []) →
          ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 = .ret l0 (.ok y, s') →
          MemKeeps s.mem s0.mem → InvOwn4 (x', s') := by
        intro s0 l0 g hg hr0 hk0
        obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        have hm1 : s1.mem = s0.mem := (mfix_checkAttrsAll v).run h1
        have hw : BlkSub v w := rets_checkAttrsAll v o s0 l1 w s1 h1
        obtain ⟨hs2, fr', rfl, henv, hca⟩ := hg w o s1 l2 y s' h2
        subst hs2
        simp only [retK, Sum.inl.injEq] at hx
        subst hx
        exact invOwn4_resume h (by rw [hm1]; exact hk0) (hw _ _)
          (fun u hu => by
            rw [henv] at hu
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
            exact hu)
          hca
      have hg : ∀ (fr' : FnFrame), ∀ (o1 : Orc) (s1 : St) (l1 : List Event) (y1 : CallFrame ⊕ Ret) (s2 : St),
          ((pure (Sum.inl (CallFrame.fn fr')) : M (CallFrame ⊕ Ret))).run o1 s1 = .ret l1 (.ok y1, s2) →
          s2 = s1 ∧ y1 = .inl (.fn fr') := by
        intro fr' o1 s1 l1 y1 s2 h2
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        exact ⟨h2.2.2.symm, h2.2.1.symm⟩
      have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
        List.all_eq_true.mpr fun a ha => by
          rw [UBFreeOracleIndepB.paramAttrs_of_InF4L hm (Array.mem_of_getElem? hf) a ha]; rfl
      simp only at hr
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        rw [Equiv.Sim.L.run_hideFrame hbv] at h1
        simp only [T.ret.injEq, Prod.mk.injEq] at h1
        obtain ⟨-, -, rfl⟩ := h1
        exact key _ (fun w o1 s1 l1 y1 s2 h => (hg _ o1 s1 l1 y1 s2 h).imp id fun e => ⟨_, e, rfl, rfl⟩) h2 (memKeeps_hideMem s false)
      · exact key _ (fun w o1 s1 l1 y1 s2 h => (hg _ o1 s1 l1 y1 s2 h).imp id fun e => ⟨_, e, rfl, rfl⟩) hr (memKeeps_refl _)

/-! ## Rule 6 (`ResumeF4Stmt`'s frame condition) -/

namespace UBFreeOracleIndepAReachResumeExamples

/-- A suspended frame with the default call fields (what `fnStep` stores for an F4 `call`). -/
def frD : FnFrame := { fn := 0, blk := 0, pc := 0, env := default }

/-- Instance: the default frame is `FrameF4`. -/
theorem frameF4_frD : FrameF4 frD :=
  UBFreeOracleIndepB.FrameF4.of_default frD (fun _ _ h => by cases h) rfl rfl rfl rfl

/-- Mutation: the same frame suspended at an `invoke` is not `FrameF4`; this is the `takeJump`
arm of `fnResume` that `ResumeF4Stmt` excludes. -/
theorem not_frameF4_invoke (n u : Jump) : ¬ FrameF4 { frD with k := .invoke n u } :=
  fun h => h.1 n u rfl

end UBFreeOracleIndepAReachResumeExamples

end Equiv.Whole.UBFreeOracleIndepAReachResume
