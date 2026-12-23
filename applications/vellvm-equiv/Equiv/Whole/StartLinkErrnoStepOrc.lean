import Equiv.Whole.StartLinkErrnoStep

/-!
# (d3) the oracle pieces: `transfer`, `patch_agree`, `patch_ok`

Proofs of the three oracle `Prop`s of `StartLinkErrnoStep`
(statements unchanged):

* `transfer : transfer_stmt`: one `machineT` step is the same at an oracle agreeing below its final
  counters. The proof is `ArgvStrEq.Oracle6Examples.machineT_agree`'s (copied, so that this file does
  not import that example file): `mstep_tickRead` and `TickReadAt`'s replay at the agreeing oracle.
* `patch_agree : patch_agree_stmt`: `patchOrc` moves only an answer that the step either does not
  read (it lies at or past the final counter) or reads and finds good (`LibChoiceOk`), in which
  case the patch's `if` does not fire.
* `patch_ok : patch_ok_stmt`: by the patch's `if`.

Axioms: the standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.Step
set_option autoImplicit false

/-- **A step is the same at an oracle that agrees below its final counters.** -/
theorem transfer : transfer_stmt := by
  intro m o o' x l z h hag
  unfold machineT SemM.cstep at h ⊢
  have hT := (mstep_tickRead (H := Mem) (cfg := {}) (m := m) (w := Who.main) threadTicks x.1) x.2
  generalize hr : (haveI : Who := Who.main;
    (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = t at h
  cases t with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s1⟩ := p
    rw [T.map_ret] at h
    injection h with hl hz
    subst hl
    have hs1 : postSt z = s1 := by
      rw [← hz]; rcases r with e | (a | b) <;> rfl
    obtain ⟨-, htr⟩ := hT o l0 r s1 hr
    rw [htr o' (fun kd n _ hn => hag kd n (hs1 ▸ hn)), T.map_ret, hz]

/-- **The patched oracle agrees with `o` below the step's final counters.** -/
theorem patch_agree : patch_agree_stmt := by
  intro o e dc s s' hok kd n hn
  unfold LibChoiceOk at hok
  unfold patchOrc
  split
  · next hb =>
    rw [hb] at hok
    cases kd with
    | env => rfl
    | int =>
      simp only [Orc.get_int]
      split
      · next hc =>
        obtain ⟨rfl, h1⟩ := hc
        exact absurd h1 (hok (by simpa [HasTicks.tick] using hn))
      · rfl
  · next hb =>
    rw [hb] at hok
    cases kd with
    | int => rfl
    | env =>
      simp only [Orc.get_env]
      split
      · next hc =>
        obtain ⟨rfl, h1⟩ := hc
        have := hok.2 (by simpa [HasTicks.tick] using hn)
        omega
      · rfl
  · next hb =>
    rw [hb] at hok
    cases kd with
    | int => rfl
    | env =>
      simp only [Orc.get_env]
      split
      · next hc =>
        obtain ⟨rfl, h1⟩ := hc
        have := hok.2 (by simpa [HasTicks.tick] using hn)
        omega
      · rfl
  · rfl

/-- **The patched oracle answers well** at the counters it patches. -/
theorem patch_ok : patch_ok_stmt := by
  intro o dc Ni Ne
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · unfold patchOrc; rw [hb]; dsimp only
    split
    · decide
    · next hc => intro h1; exact hc ⟨rfl, h1⟩
  · unfold patchOrc
    rcases hb with hb | hb <;> rw [hb] <;> dsimp only <;> split
    · decide
    · next hc => omega
    · decide
    · next hc => omega

end Equiv.Whole.StartLinkErrno.Step
