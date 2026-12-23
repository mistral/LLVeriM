import LLVM2Lean.Tests.CaseStudies.F1.MidpointIR
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Concrete
import Std.Tactic.BVDecide

/-!
# Ported F1 `midpoint`: `mid_spec` over owned memory

The port of `LLVM2Lean/Tests/CaseStudies/F1/Midpoint.lean`, in the carded layout of
`LLVM2Lean/Tests/CaseStudies/Ported/Template.lean`: the IR (`midMod`) comes from `LLVM2Lean/Tests/CaseStudies/F1/MidpointIR.lean`,
everything else is restated here, so this file's code lines are what a prover writes for the
target. The card (`LLVM2Lean/Tests/CaseStudies/F1/Midpoint.lean`) states `mid_spec` and proves it from this file's.

`mid`'s one block is walked over owned memory, as a local triple through the lens `stL`, in body
mode by `llvm_bwalk` (`LTriple.runBM_one_body`), with `midBV` irreducible there: the walk uses the
no-overflow `bv_decide` fact (`mid_noOverflow`), and the other (`mid_eq`) rewrites the value it
leaves to `midBV` rather than unfolding its 33-bit arithmetic; its `ret`'s frame pop
(`body_popFrame_keptU`) gives the caller its state back (`mid_body_kept`). The call follows by the
entry rule of a function that roots no argument (`mid_spec_local`), and the whole-state `mid_spec`
from it through `IR/Own/Bridge.lean`, with `Mem.Wf` at the call.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B1 (stEmpty s₁)

namespace CaseStudies.Ported.F1.Midpoint

open CaseStudies.F1.Midpoint (midMod midMod.f0)

section
variable [Who]

/-- The arguments of a call of `mid`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- `floor((a + b) / 2)` at width 32: the sum at 33 bits, halved by an arithmetic shift. -/
def midBV (a b : BitVec 32) : BitVec 32 :=
  ((a.signExtend 33 + b.signExtend 33).sshiftRight 1).signExtend 32

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (midBV a b))) ∧ St.Kept s₀ s

end

section
variable {w : Who}

/-- The `add nsw` of `mid` never overflows (`bv_decide`). -/
theorem mid_noOverflow (a b : BitVec 32) :
    ((b ^^^ a).sshiftRight 1).saddOverflow (b &&& a) = false := by bv_decide

/-- `mid`'s value is `midBV` (`bv_decide`). -/
theorem mid_eq (a b : BitVec 32) : (b ^^^ a).sshiftRight 1 + (b &&& a) = midBV a b := by
  unfold midBV; bv_decide

/-- **`midBV` is `floor((a + b) / 2)`** on the signed values (`Int./` by `2` rounds down). -/
theorem midBV_toInt (a b : BitVec 32) : (midBV a b).toInt = (a.toInt + b.toInt) / 2 := by
  have ha := a.toInt_lt; have ha' := a.le_toInt; have hb := b.toInt_lt; have hb' := b.le_toInt
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha ha' hb hb'
  unfold midBV
  rw [BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by omega), BitVec.toInt_sshiftRight,
    BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), Int.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]
  rw [Int.bmod_eq_of_le_mul_two (x := a.toInt + b.toInt) (by omega) (by omega),
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  rfl

attribute [local irreducible] midBV in
/-- **`mid`'s body over owned memory, keeping the caller's state**: from inside the call from
`s₀`, it returns `midBV a b` and gives the caller its state back. -/
theorem mid_body_kept (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g midMod.f0) (0, (args a b).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r) (fun v o s h r => Post a b s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hno := mid_noOverflow a b
  have he := mid_eq a b
  refine LTriple.runBM_one_body (As := []) fun R => ?_
  simp only [args]
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InK s₀) (fun _ h => h) DivPost.total)
    R []]
    using hno
  rename_i hb
  have hv : IBinOp.add.eval { nsw := true }
      (IBinOp.ashr.eval { } (IBinOp.xor.eval { } (PVal.val b) (PVal.val a)) (PVal.val 1#32))
      (IBinOp.and.eval { } (PVal.val b) (PVal.val a)) = PVal.val (midBV a b) := by
    simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, IBinOp.shiftOOR, hno, he]
  exact hb.to fun _ ⟨hk, hr⟩ => ⟨⟨by rw [hv], hk⟩, hr⟩

/-- **`mid`'s call over owned memory**, in any module whose function `g` is this `mid`: from a
caller state `s₀` where `mid` is not active, the call returns `midBV a b` and gives the caller its
state back; any owned memory passes it. -/
theorem mid_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some midMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v o s h r => Post a b s₀ v o s h ∧ MProp.emp r) (fun _ _ _ _ => False)
      DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)),
      trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact mid_body_kept _ mdl g a b _

/-- **`mid_spec`: `mid` computes `floor((a + b) / 2)`, total correctness at `-O2`.** In any module
whose function `g` is this `mid`, from any caller state where `mid` is not active and the memory is
well formed, the call of `mid(a, b)`, for every pair of `int`s, returns `midBV a b` (`midBV_toInt`:
`floor((a + b) / 2)`), keeps the caller's state (`St.Kept`), and has no UB (the `add nsw` is never
poison), no `unsupported` outcome and no divergence (`ET`). -/
theorem mid_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some midMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ := by
  llvm_from_native (mid_spec_local mdl g hg a b tys s₀)

/-- **Witness**: `mid_spec`'s hypotheses hold for `midMod`'s own `mid` from the empty
state. -/
theorem mid_pre_empty : stEmpty = stEmpty ∧ 0 ∉ stEmpty.active ∧
    midMod.funcs[0]? = some midMod.f0 ∧ stEmpty.mem.Wf :=
  ⟨rfl, by simp [stEmpty], rfl, Mem.Wf.empty⟩

/-- The values of `main`'s calls: `mid(INT_MAX, INT_MAX - 2) = INT_MAX - 1`, `mid(-7, 2) = -3`,
`mid(INT_MIN, INT_MIN) = INT_MIN`, `mid(10, 20) = 15`. -/
example : midBV (BitVec.intMax 32) (BitVec.intMax 32 - 2) = BitVec.intMax 32 - 1 ∧
    midBV (-7) 2 = -3 ∧ midBV (BitVec.intMin 32) (BitVec.intMin 32) = BitVec.intMin 32 ∧
    midBV 10 20 = 15 := by decide

/-! ### The native contracts apply at a concrete state

The body inside the call from the empty state (one frame pushed), and the call from the empty
state. -/

example (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (mid_body_kept (w := w) stEmpty midMod 0 a b call) s₁ := by
  concrete_applies

example (a b : BitVec 32) :
    Applies (mid_spec_local (w := w) midMod 0 rfl a b [] stEmpty) stEmpty := by
  concrete_applies

end

end CaseStudies.Ported.F1.Midpoint
