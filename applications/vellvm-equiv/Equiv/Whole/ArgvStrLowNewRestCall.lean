import Equiv.Whole.ArgvStrLowNewRest
import Equiv.Whole.ArgvStrStepCallBegin
import Equiv.Whole.ArgvStrAccessFreeCall

/-!
# rest arm, the `call` class

`SizeCallArmStmt` (`ArgvStrLowNewRestSeam`): `fnStep {} m fr` at a `call` head of a module of the
setting, from a well-formed memory, ends with no more blocks than it started with.

| part of `fnStep`'s `.call` arm | handling | the count |
|---|---|---|
| `beginCall` at a defined or declared callee | plain site, arguments and callee attributes (`callSite_F6`, `declAttrsNil_F6`, `modFacts_F6`) | the state is kept (`sk_beginCall`'s `KeepsSt`): `checkCallArgs` reads, no `byval` so no copy, `copyCharge = 0` |
| `beginCall` at an indirect callee | excluded (`callFacts_of_corrP`, `CallPlain.direct`) | - |
| `beginCall` at an intrinsic | memcpy/memmove/memset (`CallPlain.intr`) | the seam `SizeIntrArmStmt` |
| a `tail` call's `hideFrame fn ρ true` | `tail`/`musttail` included, no premise on `c.tail` | a view (`viewK_hideFrame`) |
| `tgt.retAttrs m` | a lookup | a view (`viewK_targetRetAttrs`) |

`Mem.Wf` after `beginCall` is `wfK_beginCall`. `sizeCallArm_of : SizeIntrArmStmt → SizeCallArmStmt`.

Nothing is assumed: no `axiom`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open LLVM2Lean.IR.CallKept

/-- **The intrinsic arm of `beginCall`**: at an intrinsic `call` head of a module
of the setting, from a well-formed memory, `beginCall` ends with no more blocks. -/
def SizeIntrArmStmt : Prop :=
  ∀ {p : Equiv.Fragment.Prog} {m : Module}, Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
    ∀ {g : FnId} {fn : Func}, m.funcs[g]? = some fn → ∀ {l : Nat} {b : Block},
    fn.blocks[l]? = some b → ∀ {pc : Nat} {c : Call}, b.insts[pc]? = some (.call c) →
    ∀ {i : Intrinsic}, c.callee = .intrinsic i →
    ∀ (ρ : Env) (o : Orc) (s : St) (ev : List Event) (r : CallTarget ⊕ Val) (s' : St),
      s.mem.Wf →
      (letI : Who := Who.main; (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)).run o s)
        = .ret ev (.ok r, s') →
      s'.mem.blocks.size ≤ s.mem.blocks.size

/-- **The callee arm**: `beginCall` at a defined or declared callee keeps the state. -/
theorem beginCall_callee_keeps {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat}
    {c : Call} (hi : b.insts[pc]? = some (.call c))
    (hcal : (∃ f, c.callee = .defined f) ∨ ∃ d, c.callee = .external d)
    (ρ : Env) (o : Orc) (s : St) (ev : List Event) (r : CallTarget ⊕ Val) (s' : St)
    (hr : (letI : Who := Who.main; (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)).run o s)
        = .ret ev (.ok r, s')) : s' = s := by
  letI : Who := Who.main
  obtain ⟨hsa, hsr, harg⟩ := callSite_F6 hp hc hg hb hi
  have hSK := sk_beginCall (sb := 0) (o := o) {} m (declAttrsNil_F6 hp hc)
    (fun _ _ hg' => modFacts_F6 hp hc hg') fn ρ c hsa hsr harg hcal
  exact hSK.2.post hr

/-- **`SizeCallArmStmt` from the intrinsic arm**: the callee arm keeps the state, an indirect callee
is excluded, and the tail's `hideFrame` and the `retAttrs` lookup are views. -/
theorem sizeCallArm_of (hI : SizeIntrArmStmt) : SizeCallArmStmt := by
  intro p m hp hc fr fn b c hfn hb hi o s s' l y hW h0
  letI : Who := Who.main
  have h1 := h0
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi] at h1
  obtain ⟨l1, r, s1, l2, h2, h3⟩ := run_bind_ok_inv h1
  have hs1 : s1.mem.blocks.size ≤ s.mem.blocks.size := by
    obtain ⟨hcp, -⟩ := callFacts_of_corrP hp hc hfn hb hi
    cases hcal : c.callee with
    | intrinsic i => exact hI hp hc hfn hb hi hcal fr.env o s l1 r s1 hW h2
    | indirect q => exact absurd hcal (hcp.direct q)
    | defined f =>
      rw [beginCall_callee_keeps hp hc hfn hb hi (.inl ⟨f, hcal⟩) fr.env o s l1 r s1 h2]
      exact Nat.le_refl _
    | external d =>
      rw [beginCall_callee_keeps hp hc hfn hb hi (.inr ⟨d, hcal⟩) fr.env o s l1 r s1 h2]
      exact Nat.le_refl _
  have hW1 : s1.mem.Wf := by
    have := (wfK_beginCall (w := Who.main) {} m fn fr.env c).run (o := o) (s := s) hW
    rw [h2] at this
    exact this
  refine Nat.le_trans ?_ hs1
  cases r with
  | inr v =>
    rw [run_pure] at h3; cases h3; exact Nat.le_refl _
  | inl tgt =>
    simp only at h3
    have hra : ∀ {s2 s3 : St} {l3 : List Event} {cr : ParamAttrs},
        (tgt.retAttrs m : M ParamAttrs).run o s2 = .ret l3 (.ok cr, s3) → s2.mem.Wf →
        s3.mem.blocks.size ≤ s2.mem.blocks.size :=
      fun h hw => size_le_of_view viewK_targetRetAttrs hw h
    split at h3
    · obtain ⟨_, _, s2, _, h4, h5⟩ := run_bind_ok_inv h3
      obtain ⟨_, cr, s3, _, h6, h7⟩ := run_bind_ok_inv h5
      rw [run_pure] at h7; cases h7
      have hW2 : s2.mem.Wf := by
        have := ((viewK_hideFrame (w := Who.main) fn fr.env true).wfK).run (o := o) (s := s1) hW1
        rw [h4] at this; exact this
      exact Nat.le_trans (hra h6 hW2) (size_le_of_view (viewK_hideFrame _ _ _) hW1 h4)
    · obtain ⟨_, cr, s3, _, h6, h7⟩ := run_bind_ok_inv h3
      rw [run_pure] at h7; cases h7
      exact hra h6 hW1

end Equiv.Whole.ArgvStrEq
