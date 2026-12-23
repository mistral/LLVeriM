import Equiv.Whole.StartLinkRel
import Equiv.Whole.UBFreeOracleIndepBBridge

/-!
# The start link: the control, call and return arms of `R`'s step simulation

Proofs for `StartLinkRel.stepSim_stmt` at the classes `.ctl`, `.call` and `.ret`,
with two small helpers of the start-link assembly:

* `noWrapGepL_of_corrP`: `NoWrapGep p` gives `NoWrapGepL m` from `CorrP p m` alone
  (`UBFreeOracleIndepB.noWrapGepL_of_setting` reads only that conjunct of `Setting`);
* `agree_of_obsSame`: `Agree` transfers along `ObsSame` on its LLVM2Lean side.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkRelCtl

open Equiv.Whole.UBFreeOracleIndepB Equiv.Fragment Equiv.FragX Equiv.Corr in
/-- **The `NoWrapGep` bridge from `CorrP`**: `noWrapGepL_of_setting`'s proof, which uses only the
`CorrP` conjunct of `UBFreeF4.Setting`. -/
theorem noWrapGepL_of_corrP {p : Equiv.Fragment.Prog} {m : Module}
    (hc : Equiv.Corr.CorrP p m) (h : UBFreeOracleIndep.NoWrapGep p) : NoWrapGepL m := by
  obtain ⟨⟨_ws, hc⟩, -⟩ := hc
  intro fn hfn
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d, w, hd, hR⟩ := hm fn hfn
  rw [Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  refine gepOkL_of_func hR (gepTop_lower _ _ _ _ d0 ?_)
  intro b hb
  unfold UBFreeOracleIndep.NoWrapGep UBFreeOracleIndep.noWrapGep at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hbk := (h.1 d0 hd0 b hb).1.2
  simp only [List.all_eq_true] at hbk ⊢
  intro x hx
  exact gepTopOk_of_noWrapGepI _ (hbk x hx)

/-- **`Agree` along `ObsSame`**: an observation agreeing with `y` agrees with every
`z` observed the same as `y`. -/
theorem agree_of_obsSame {V W : Type} {VR : V → W → Prop} {x : Obs V} {y z : Obs W}
    (h : Agree VR x y) (h' : StartLink.ObsSame y z) : Agree VR x z := by
  cases x with
  | fin o e =>
    cases y with
    | fin o' e' =>
      cases z with
      | fin o'' e'' =>
        obtain ⟨rfl, rfl⟩ := h'
        exact h
      | div _ => exact h'.elim
    | div _ => exact h.elim
  | div c =>
    cases y with
    | fin _ _ => exact h.elim
    | div c' =>
      cases z with
      | fin _ _ => exact h'.elim
      | div c'' =>
        obtain ⟨h1, h2, h3⟩ := h
        obtain ⟨h4, h5⟩ := h'
        exact ⟨h1, h4.1 h2, h3.trans h5⟩

end Equiv.Whole.StartLinkRelCtl
