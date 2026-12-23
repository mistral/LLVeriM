import Equiv.Whole.StartLink
import Equiv.Whole.StartLinkWfLink
import Equiv.Whole.StartLinkWfProof

/-!
# The start link succeeds and `startL` starts `m`

The first two conjuncts of `StartLink.startLinkCore_stmt` (StartLink.lean), under its premises:
`Start.link m = .ok lm` for some `lm`, and v0.3.1's `startL m file` (Defs.lean:100) gives `main`'s
index and argument set-up. The run transfer is the third conjunct.

* `Start.link` (Start.lean:399-411): `refusal? m = none` is a premise; `mainOf? m` finds `main`
  (`CorrP` gives it, as `mainIdx`); `startFunc` succeeds and the linked module passes `Module.wf`
  by `StartLinkWf.link_check_of_shape` (StartLinkWfLink.lean:578), which needs `m.wf`, target
  x86, `Shape m` and `main.ty ∈ {tyA, tyB}` (all from `InF4`/`CorrP`).
* `startL`: `mainIdx m = some f` is `mainOf?`'s index, and `mainArgsL file main` is `.ok` for
  `main : i32()` and `main : i32(i32, ptr)`.

The proof may drop premises it does not use; the statement keeps `startLinkCore_stmt`'s so that
the composition is direct.

The statement (`_stmt` def) and its proof `linkOk`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Fragment

namespace Equiv.Whole.StartLinkC4
set_option autoImplicit false

open Equiv.Whole.StartLink (StartFileOk)

/-- **The link succeeds and `startL` starts `m`**: the first two conjuncts of
`startLinkCore_stmt`, at its premises. -/
def linkOk_stmt : Prop :=
  ∀ (p : Prog) (m : Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m → GlueF4.RunHypF4 p →
    StartFileOk file → UBFreeOracleIndep.NoWrapGep p → GlueF3.ArgcFileOk m file →
    Start.refusal? m = none →
    (∃ lm, Start.link m = .ok lm) ∧ ∃ f args, startL m file = some (f, args)

/-! ## The proof -/

theorem linkOk : linkOk_stmt := by
  intro p m file hp _ hc _ _ _ _ href
  have h6 := hp.inF5.inF6.inF6fr
  obtain ⟨f, main, hmo, hmain, hty⟩ := StartLinkWf.mainOf_of_F6fr h6 hc.2
  obtain ⟨ws, hw⟩ := hc.1
  obtain ⟨start, h1, h2⟩ := StartLinkWf.link_check_of_shape false
    ((Module.check_iff m).1 hw.check) hw.target (StartLinkWf.shape_of_F6fr h6 ⟨ws, hw⟩) hmain hty
  refine ⟨⟨Start.linkWith m main start, ?_⟩, ?_⟩
  · unfold Start.link
    simp only [href, hmo, h1]
    rw [(Module.check_iff _).1 h2]
  · have hmi : mainIdx m = some f := by
      unfold Start.mainOf? at hmo
      unfold mainIdx
      cases hf : m.funcs.findIdx? (·.name == "main") with
      | none => simp [hf] at hmo
      | some g =>
        simp only [hf] at hmo
        cases hg : m.funcs[g]? with
        | none => simp [hg] at hmo
        | some x => simp [hg] at hmo; rw [hmo.1]
    cases ha : (mainArgsL file main : Except String (M (List Val))) with
    | ok args => exact ⟨f, args, by simp [startL, hmi, hmain, ha]⟩
    | error e =>
      exfalso
      rcases hty with h | h <;>
        simp [mainArgsL, h, StartLinkWf.tyA, StartLinkWf.tyB, pure, Except.pure, bind, Except.bind] at ha

end Equiv.Whole.StartLinkC4
