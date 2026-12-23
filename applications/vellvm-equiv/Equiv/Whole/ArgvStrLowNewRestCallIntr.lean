import Equiv.Whole.ArgvStrLowNewRestCall
import Equiv.Whole.ArgvStrStepMemIntr
import Equiv.Whole.ArgvStrAccessFreeCall
import Equiv.Whole.UBFreeOracleIndepAEnvAvoid

/-!
# F5 (c), rest arm, `call` class: the intrinsic branch of `beginCall`

`sizeIntrArm : SizeIntrArmStmt` (the seam of `ArgvStrLowNewRestCall`), by
`size_beginCall_intr`: at a `call` head of a module of the setting (`InF6`, `CorrP`) whose callee
is an intrinsic, a returning run of `beginCall {} m fn ρ c` ends with no more blocks than it
started with. `sizeCallArm_of` (`ArgvStrLowNewRestCall`) composes it with the callee arm
into `SizeCallArmStmt`; `sizeCallArm := sizeCallArm_of sizeIntrArm` closes that seam here.

| step of `beginCall`'s `.intrinsic` branch | F6 | why the count does not grow |
|---|---|---|
| the intrinsic | `memcpy`, `memmove` or `memset` (`callFacts_of_corrP`'s `CallPlain.intr`) | |
| the ABI checks, `argsRefusal?`, the `byval` guard, the `tail` hide, `vaTailTag`, `intrinsicRefusal?` | no attributes, `tail` none or `notail` (`memIntrSite_F6`) | gone (`beginCall_memIntr`) |
| `evalCallArgs` | plain arguments, no copy | keeps the state (`sk_evalCallArgs`) |
| `Intrinsic.exec` | without the cap (`cfg = {}`) | a copy (`copyRun_intrExec`) keeps every block record (`size_of_memCopyOk`) |
| `callResult` | the result is `unit`, no attributes | `pure unit` (`callResult_unit`) |

The count is in fact kept (`=`); `Mem.Wf` is not needed.

Nothing is assumed: no `axiom`, no `sorry`. Rule 6 is in `ArgvStrLowNewRestCallIntrExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- A call of an intrinsic in a module of the setting is a memory intrinsic's (`.mem` kind). -/
theorem strInstKind_intr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) {i : Intrinsic} (hcal : c.callee = .intrinsic i) :
    strInstKind (.call c) = .mem := by
  obtain ⟨hP, -⟩ := callFacts_of_corrP hp hc hg hb hi
  rcases hP.intr i hcal with rfl | rfl | rfl <;> simp [strInstKind, hcal]

/-- **The intrinsic branch of `beginCall`** keeps the block count: a returning run of `beginCall`
at an intrinsic call of a module of the setting ends with no more blocks than it started with.
It needs no `Mem.Wf`; the seam's `Mem.Wf` premise is unused. -/
theorem size_beginCall_intr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) {i : Intrinsic} (hcal : c.callee = .intrinsic i)
    (ρ : Env) (o : Orc) (s : St) (ev : List Event) (r : CallTarget ⊕ Val) (s' : St)
    (hr : (letI : Who := Who.main; (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)).run o s)
      = .ret ev (.ok r, s')) :
    s'.mem.blocks.size ≤ s.mem.blocks.size := by
  letI : Who := Who.main
  have hk := strInstKind_intr hp hc hg hb hi hcal
  obtain ⟨i', fty, la0, la1, la2, la3, tk, rfl, hi', htk, harg, -⟩ :=
    memIntrSite_F6 hp hc hg hb hi hk
  cases hcal
  rw [beginCall_memIntr m fn ρ i fty _ tk (fun a ha => (harg a ha).1) htk] at hr
  obtain ⟨l1, vs, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
  have e1 : s1 = s := (sk_evalCallArgs (sb := 0) (o := o) {} (ρ := ρ) (ps := []) (fun _ => rfl)
    _ harg none).2.post h1
  subst e1
  obtain ⟨l3, v, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
  obtain ⟨-, hcp, hv⟩ := Equiv.Whole.UBFreeOracleIndepAMem.copyRun_intrExec
    (a := s1.addrs) (mm := s1.mem) i vs fty _ rfl hi' o s1 l3 (.ok v) s3 rfl rfl h3
  obtain rfl := hv v rfl
  have hat : [la0, la1, la2, la3].all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (harg a ha).1
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind, run_pure] at h4
  cases h4
  exact Nat.le_of_eq (Equiv.Whole.UBFreeOracleIndepAEnvAvoid.size_of_memCopyOk hcp)

/-- **The intrinsic arm of `beginCall`** (the seam `SizeIntrArmStmt`). -/
theorem sizeIntrArm : SizeIntrArmStmt := by
  intro _ _ hp hc _ _ hg _ _ hb _ _ hi _ hcal ρ o s ev r s' _ hr
  exact size_beginCall_intr hp hc hg hb hi hcal ρ o s ev r s' hr

/-- **The call class of the rest arm** (`SizeCallArmStmt`):
callee arm (`sizeCallArm_of`) with the intrinsic arm. -/
theorem sizeCallArm : SizeCallArmStmt := sizeCallArm_of sizeIntrArm

end Equiv.Whole.ArgvStrEq
