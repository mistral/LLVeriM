import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Second proof of `float_to_int` (family F6, `to_i32_spec` at `-O1`), independent of `LLVM2Lean/Tests/CaseStudies/F6`

```c
__attribute__((noinline)) int to_i32(double x) { return (int)x; }
```

`bench/cases/f6/ll/float_to_int.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f6/float_to_int.yaml`. `to_i32` (`f0`) is one block: `fptosi double %x to i32`, `ret`.
Its return has no `noundef`, so an out-of-range conversion returns poison and is not UB in
`to_i32` itself.

The value of a double is read off its encoding by `FVM.IEEEFloat.toRat?` (`±n/d`, `d` a power of two),
not by `FP.fptoi`, so the specification does not restate the semantics.

The body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
on its one block (`LTriple.runBM_one`, the conversion's step from `IR/Own/Float.lean`), giving the
caller its state back at the `ret` (`to_i32_body_kept`); the call from the body by the entry rule
of a function that roots no argument (`to_i32_spec_local`). The whole-state contract
`to_i32_spec` follows through `IR/Own/Bridge.lean`, with `Mem.Wf` at the call.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B1 (stEmpty s₁)
open BenchProofs.OwnTests.Concrete (Applies)

namespace CaseStudies.Second.FloatToInt

ll_def ftiMod "
; ModuleID = 'src/float_to_int.c'
source_filename = \"src/float_to_int.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [19 x i8] c\"%d %d %d %u %u %d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @to_i32(double noundef %x) local_unnamed_addr #0 {
entry:
  %conv = fptosi double %x to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @to_u32(double noundef %x) local_unnamed_addr #0 {
entry:
  %conv = fptoui double %x to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local signext i8 @to_i8(float noundef %x) local_unnamed_addr #0 {
entry:
  %conv = fptosi float %x to i8
  ret i8 %conv
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 256) i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @to_i32(double noundef -1.239000e+02)
  %call1 = tail call i32 @to_i32(double noundef f0x41DFFFFFFFF9999A)
  %call2 = tail call i32 @to_i32(double noundef f0xC1E00000001CCCCD)
  %call3 = tail call i32 @to_u32(double noundef f0x41EFFFFFFFF00000)
  %call4 = tail call i32 @to_u32(double noundef -7.500000e-01)
  %call5 = tail call signext i8 @to_i8(float noundef -1.289000e+02)
  %conv = sext i8 %call5 to i32
  %call6 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4, i32 noundef %conv)
  %add = add nsw i32 %call, 200
  %and = and i32 %add, 255
  ret i32 %and
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
"

section
variable [Who]

/-- The arguments of a call of `to_i32`. -/
def args (x : BitVec 64) : List Val := [.int 64 (.val x)]

/-- `x` truncated toward zero, `x = ±n/d`: `±(n / d)`. -/
def truncQ (neg : Bool) (n d : Nat) : Int := if neg then -((n / d : Nat) : Int) else ((n / d : Nat) : Int)

/-- `-2^31 - 1 < ±n/d < 2^31`: the truncation is an `i32`. -/
def InRange (neg : Bool) (n d : Nat) : Prop := if neg then n < (2 ^ 31 + 1) * d else n < 2 ^ 31 * d

instance (neg : Bool) (n d : Nat) : Decidable (InRange neg n d) := by unfold InRange; infer_instance

/-- The specification of `to_i32 x`: the truncation of `x` when it lies in `(-2^31 - 1, 2^31)`,
poison otherwise (out of range, infinite or NaN; `LangRef c46feed:13380-13396`). -/
def spec (x : BitVec 64) : PVal 32 :=
  match FVM.IEEEFloat.toRat? FTy.double.fmt (FP.core .double x) with
  | some (neg, n, d) => if InRange neg n d then .val (BitVec.ofInt 32 (truncQ neg n d)) else .poison
  | none => .poison

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

abbrev Post (x : BitVec 64) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (spec x)) ∧ St.Kept s₀ s

end

section
variable {w : Who}

open Float.Model in
/-- `n` shifted right by `k` bits through core's extended mantissa is `n / 2^k`. -/
theorem shr_mantissa (em : UnpackedFloat.ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => simp [HShiftRight.hShiftRight, Nat.repeat]
  | succ k ih =>
    show (Nat.repeat UnpackedFloat.ExtendedMantissa.shiftRightOne (k + 1) em).mantissa = _
    rw [Nat.repeat]
    change (em >>> k).mantissa / 2 = _
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

open Float.Model in
/-- Core's truncation of `±m·2^e` is `±(m·2^e⁺ / 2^e⁻)`, the quotient of `toRat?`'s numerator by
its denominator. -/
theorem roundToInt_eq (s : UnpackedFloat.Sign) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt s m e = s.apply ((m * 2 ^ e.toNat / 2 ^ (-e).toNat : Nat) : Int) := by
  simp only [UnpackedFloat.roundToInt, UnpackedFloat.decreaseExponent,
    UnpackedFloat.shiftToExponent, shr_mantissa,
    UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, Nat.shiftLeft_eq, Int.sub_zero]
  have : (0 - (e - (e.toNat : Int))).toNat = (-e).toNat := by omega
  rw [this]

open Float.Model in
/-- The semantics' conversion (`FP.fptoi`, through `FVM.IEEEFloat.toInt` at `rtz`) is the
specification: `some` of the truncation in range, `none` (poison) otherwise. -/
theorem fptoi_spec (x : BitVec 64) :
    FP.fptoi true 32 .double x = match spec x with | .val v => some v | .poison => none := by
  refine (FP.fptoi_core true 32 .double x).trans ?_
  simp only [spec, FVM.IEEEFloat.toRat?, FP.unpack]
  generalize FVM.IEEEFloat.unpack FTy.double.fmt (FP.core .double x) = u
  rcases u with s | _ | s | ⟨s, m, e, h⟩
  · rfl
  · rfl
  · cases s <;> decide
  · simp only [ite_true, roundToInt_eq]
    generalize m * 2 ^ e.toNat = n
    have hd : 0 < 2 ^ (-e).toNat := Nat.two_pow_pos _
    generalize 2 ^ (-e).toNat = d at hd ⊢
    have h1 := Nat.div_lt_iff_lt_mul (x := n) (y := 2 ^ 31) hd
    have h2 := Nat.div_lt_iff_lt_mul (x := n) (y := 2 ^ 31 + 1) hd
    cases s <;> simp only [UnpackedFloat.Sign.apply, InRange, truncQ,
      show (UnpackedFloat.Sign.negative == .negative) = true from rfl,
      show (UnpackedFloat.Sign.positive == .negative) = false from rfl, ite_true, ite_false,
      Bool.false_eq_true, show (32 - 1 : Nat) = 31 from rfl] <;>
    generalize n / d = q at h1 h2 ⊢
    · by_cases hr : n < (2 ^ 31 + 1) * d
      · have : -2 ^ 31 ≤ -(q : Int) ∧ -(q : Int) < 2 ^ 31 := by omega
        simp only [hr, this, and_self, ↓reduceIte]
      · have : ¬ (-2 ^ 31 ≤ -(q : Int) ∧ -(q : Int) < 2 ^ 31) := by omega
        simp only [hr, this, ↓reduceIte]
    · by_cases hr : n < 2 ^ 31 * d
      · have : -2 ^ 31 ≤ (q : Int) ∧ (q : Int) < 2 ^ 31 := by omega
        simp only [hr, this, and_self, ↓reduceIte]
      · have : ¬ (-2 ^ 31 ≤ (q : Int) ∧ (q : Int) < 2 ^ 31) := by omega
        simp only [hr, this, ↓reduceIte]

theorem spec_of_some {x : BitVec 64} {r : BitVec 32} (h : FP.fptoi true 32 .double x = some r) :
    spec x = .val r := by
  rw [fptoi_spec] at h; split at h <;> simp_all

theorem spec_of_none {x : BitVec 64} (h : FP.fptoi true 32 .double x = none) :
    spec x = .poison := by
  rw [fptoi_spec] at h; split at h <;> simp_all

/-- **`to_i32`'s body over owned memory, keeping the caller's state**: from inside the call from
`s₀`, it returns `spec x` and gives the caller its state back. -/
theorem to_i32_body_kept (s₀ : St) (mdl : Module) (g : FnId) (x : BitVec 64)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ftiMod.f0) (0, (args x).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r) (fun v o s h r => Post x s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]
  vcs_eq 2
  all_goals simp_all [spec_of_some, spec_of_none]

/-- **`to_i32`'s call over owned memory**, in any module whose function `g` is this `to_i32`:
from a caller state `s₀` where it is not active, the call returns `spec x` and gives the caller its
state back; any owned memory passes it. -/
theorem to_i32_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args x, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v o s h r => Post x s₀ v o s h ∧ MProp.emp r) (fun _ _ _ _ => False)
      DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact to_i32_body_kept _ mdl g x _

/-- **`to_i32`, total correctness at `-O1`** (the card's `to_i32_spec`): in any module whose
function `g` is this `to_i32`, from any caller state where it is not active and the memory is
well formed, the call returns `spec x` (the truncation of `x` when `-2^31 - 1 < x < 2^31`, poison
otherwise), keeps the caller's state, and has no UB, no `unsupported` outcome and no divergence. -/
theorem to_i32_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃Post x s₀; ET⦄ := by
  llvm_from_native (to_i32_spec_local mdl g hg x tys s₀)

/-- In range, `spec x` is the truncation, not poison. -/
theorem spec_in_range {x : BitVec 64} {neg : Bool} {n d : Nat}
    (hx : FVM.IEEEFloat.toRat? FTy.double.fmt (FP.core .double x) = some (neg, n, d))
    (hr : InRange neg n d) : spec x = .val (BitVec.ofInt 32 (truncQ neg n d)) := by
  simp [spec, hx, hr]

/-- The card's edge inputs (`expected.ir`, the `-O1` literals): 2147483647.9 gives `INT_MAX`,
-2147483648.9 gives `INT_MIN`; the mutant's 2147483648.0 (`float_to_int_oor`) gives poison. -/
theorem spec_card : spec 0x41DFFFFFFFF9999A#64 = .val 2147483647#32 ∧
    spec 0xC1E00000001CCCCD#64 = .val (-2147483648#32) ∧
    spec 0x41E0000000000000#64 = .poison := by
  decide

/-- **Witness**: the hypotheses can hold. In `ftiMod` itself `to_i32` is function 0,
and the empty state has no active function and a well-formed memory. -/
theorem to_i32_pre_empty :
    ftiMod.funcs[0]? = some ftiMod.f0 ∧ stEmpty = stEmpty ∧ 0 ∉ stEmpty.active ∧
      stEmpty.mem.Wf :=
  ⟨rfl, rfl, by simp [stEmpty], Mem.Wf.empty⟩

/-! ### The native contracts apply at a concrete state

The body inside the call from the empty state (one frame pushed), and the call from the empty
state. -/

example (x : BitVec 64) (call : CallTarget → M Ret) :
    Applies (to_i32_body_kept (w := w) stEmpty ftiMod 0 x call) s₁ := by
  concrete_applies

example (x : BitVec 64) :
    Applies (to_i32_spec_local (w := w) ftiMod 0 rfl x [] stEmpty) stEmpty := by
  concrete_applies

end

end CaseStudies.Second.FloatToInt
