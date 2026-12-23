import Equiv.Whole.StartLinkActsU

/-!
# The start link: `EnvResumeArm` (activeActsU, the environment frame's resume)

Assembly `StartLinkActsU`, arm `EnvResumeArm`; `FnResumeArm`. `EnvFrame.resume`
(llvm2lean `IR/Sem/Callback.lean`) keeps both lengths `lenP`:

* `.ret v` into the start frame (`exit = some .main`): `setAtexit` only;
* `.ret v` into a frame already in exit processing: nothing;
* `.ret v` into a callback's environment frame (`exit = none`): `Act.setCbLate` (rewrites the
  head activation, length kept), `noteHeld` (`envHeld` only), `memWrite` (`mem` only);
* `.unwind p`: nothing, or a `throw`.

and what it returns is the same frame, possibly with a new `exit` (so `started` is unchanged), or a
result. The frame is suspended, so it is unstarted (`SuspOk`), and `fnCount (.env e :: st) =
fnCount st`: `DepthInv` holds after the resume.

* `setCbLate_length`, `fixes_lenP_envResume`, `rets_envResume_started` (proved).
* `envResumeArm : EnvResumeArm` (proved), no premise beyond the Prop's own.
-/

namespace Equiv.Whole.StartLinkActsU

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)

set_option autoImplicit false

/-- `Act.setCbLate` rewrites the head activation only. -/
theorem setCbLate_length (l : CalleeLate) (a : List Act) :
    (Act.setCbLate l a).length = a.length := by
  cases a <;> rfl

/-- **`EnvFrame.resume` keeps both lengths.** -/
theorem fixes_lenP_envResume [Who] (e : EnvFrame) (r : Ret) :
    Fixes lenP (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    repeat (first
      | exact Fixes.throw' _
      | exact Fixes.pure' _
      | exact Fixes.get'
      | exact Fixes.liftExcept' _
      | (refine Fixes.modify' fun s => ?_
         simp [lenP, StG.setAtexit, StG.setActs, StG.noteHeld, StG.setEnvHeld,
           setCbLate_length])
      | (refine Fixes.bind ?_ fun _ => ?_)
      | (unfold unsupported)
      | (unfold memWrite getMem setMem)
      | split
      | (dsimp only))
  | unwind _ =>
    dsimp only
    repeat (first
      | exact Fixes.throw' _
      | exact Fixes.pure' _
      | exact Fixes.emit' _
      | (refine Fixes.bind ?_ fun _ => ?_)
      | (unfold unsupported)
      | split
      | (dsimp only))

/-- **What `EnvFrame.resume` returns**: the frame, with `started` unchanged, or a result. -/
theorem rets_envResume_started [Who] (e : EnvFrame) (r : Ret) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c → ∃ e', c = .env e' ∧ e'.started = e.started)
      (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc; exact ⟨_, rfl, rfl⟩)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  | unwind q =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

/-- **`EnvResumeArm`** (proved). -/
theorem envResumeArm : EnvResumeArm := by
  intro m f args o _ r e st s _ hD l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨⟨he0, hS⟩, hl⟩ := hD
  have hL : lenP s' = lenP s := (fixes_lenP_envResume e r).run hrun
  have hR := rets_envResume_started e r o s l y s' hrun
  cases y with
  | inl c =>
    obtain ⟨e', rfl, he'⟩ := hR c rfl
    simp only [FVM.retK, Sum.inl.injEq] at hk; subst hk
    refine ⟨hS, ?_⟩
    rw [hL, hl, he', he0]
    simp [fnCount]
  | inr r' =>
    simp only [FVM.retK, Sum.inl.injEq] at hk; subst hk
    exact ⟨hS, by rw [hL, hl]; rfl⟩

end Equiv.Whole.StartLinkActsU
