import Equiv.Whole.UBFreeVC

/-!
# Proofs of the `UBFreeVC` statements

The statements are in `UBFreeVC`.
This file proves them; it changes no statement.
-/

namespace Equiv.Whole.UBFreeVC

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

set_option autoImplicit false

/-- A run's outcome after `Exec.finish` is `ub` exactly when it was `ub` before. -/
theorem finish_ub_iff (r : Except Outcome Ret) (s : St) (why : _) (s' : St) :
    Exec.finish (r, s) = (.error (.ub why), s') ↔ r = .error (.ub why) ∧ s = s' := by
  rcases r with e | r
  · simp [Exec.finish]
  · cases r <;> simp [Exec.finish]

theorem vcgen_sound : vcgen_sound_stmt := by
  intro m file hv f args hs o ho evs why s heq
  have h := (hv f args hs).le_wp o St.init [] ⟨ho, rfl⟩
  rw [SemM.wp_eq] at h
  unfold runL at heq
  revert h heq
  cases (runSetup {} m (mainSetupG m f args)).run o St.init with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    intro heq h
    rw [T.map_ret] at heq
    injection heq with _ hp
    obtain ⟨rfl, -⟩ := (finish_ub_iff r s' why s).1 hp
    exact h
  | div t => intro heq _; cases heq

theorem vcgen_complete : vcgen_complete_stmt := by
  intro m file hu f args hs
  refine (SemM.triple_iff _ _ _ _).2 ?_
  rintro o s h ⟨ho, rfl⟩
  rw [SemM.wp_eq]
  have hu' := hu f args hs o ho
  unfold runL at hu'
  revert hu'
  cases (runSetup {} m (mainSetupG m f args)).run o St.init with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    intro hu'
    rcases r with e | a
    · show NotUB e
      cases e with
      | ub why =>
        exact hu' l why s' (by rw [T.map_ret]; rfl)
      | _ => trivial
    · trivial
  | div t => intro _; trivial

theorem triple_noUB_of_ET : triple_noUB_of_ET_stmt := by
  intro α x P Q hx
  refine (SemM.triple_iff _ _ _ _).2 fun o s h hp => ?_
  have h1 := hx.le_wp o s h hp
  have h2 := SemM.wp_mono_at (EU' := fun e _ _ => NotUB e) (post' := Q)
    (fun _ _ _ hq => hq) (fun _ _ _ hf => hf.elim) h1
  rw [SemM.wp_eq] at h2 ⊢
  revert h2
  cases x.run o s with
  | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact id
  | div t => intro _; trivial

theorem not_vc_constwrite : not_vc_constwrite_stmt := not_vc_constwrite_of_sound vcgen_sound

theorem vc_of_call : vc_of_call_stmt := by
  intro m file f vs R hs hi hc f' args hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  haveI : Who := Who.main
  unfold runSetup mainSetupG
  simp only [bind_assoc, pure_bind]
  refine Triple.bind _ _ _ hi fun _ => ?_
  rw [runM_call_rootStack]
  refine Triple.bind _ _ _ ⟨fun o s hh hp => hc.le_wp o s hh hp.1⟩ fun r => ?_
  refine ⟨fun o s hh ⟨⟨v, hv⟩, hn⟩ => ?_⟩
  subst hv
  rw [SemM.wp_eq, runM_rootStack_ret {} m v o hn]
  trivial

theorem vc_of_call_nodecls : vc_of_call_nodecls_stmt := by
  intro m file f vs R hm hs hi hc
  haveI : Who := Who.main
  refine vc_of_call m file f vs (fun o s h => R o s h ∧ s.atexit.handlers = []) hs
    ⟨fun o s hh hp => SemM.wp_mono_at (EU := fun e _ _ => NotUB e) (D := DivPost.partial)
      (fun _ _ _ hq => ⟨hq, hq.2⟩) (fun _ _ _ h => h) (hi.le_wp o s hh hp)⟩ ?_
  exact triple_and_anyE ⟨fun o s hh hp => hc.le_wp o s hh hp.1⟩
      ⟨fun o s hh hn => (Module.call_noHandlers {} hm _).le_wp o s hh hn.2⟩

end Equiv.Whole.UBFreeVC
