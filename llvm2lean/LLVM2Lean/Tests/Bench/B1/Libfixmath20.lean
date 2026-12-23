-- Embeds IR compiled from libfixmath (MIT License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `libfixmath-pr-20`: `fix16_lerp32`

`fix16_lerp32(a, b, f) = (a·(2³² − f) + b·f) >> 32`. The buggy version computes the weight of `a`
as `(u32)(0 − f)`, which is `0` instead of `2³²` at `f = 0`.

The case's property: for `f = 0` and `0 ≤ a, b < 2³¹`, the result is `a`.

Each body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
on its one block (`LTriple.runBM_one`); the call from the body by the entry rule of a function that roots no
argument (`ltripleL_call_unrooted`). The fixed contract carries the caller's state (`St.Kept s₀`)
as a pure fact of its postcondition (`fixed_spec_local`). The whole-state statements follow
through `IR/Own/Bridge.lean`, with `Mem.Wf` at the call (`fixed_spec`, `buggy_spec` and their
corollaries); the bug theorem from the native contract (`ltripleL_forces`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)


-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libfixmath20.fixed "; ModuleID = 'libfixmath-pr-20__fixed.ll'
source_filename = \"libfixmath/fix16.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind readnone uwtable willreturn
define dso_local i32 @fix16_lerp32(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 {
  %4 = sext i32 %0 to i64
  %5 = zext i32 %2 to i64
  %6 = sub nsw i64 4294967296, %5
  %7 = mul nsw i64 %4, %6
  %8 = sext i32 %1 to i64
  %9 = zext i32 %2 to i64
  %10 = mul nsw i64 %8, %9
  %11 = add nsw i64 %7, %10
  %12 = ashr i64 %11, 32
  %13 = trunc i64 %12 to i32
  ret i32 %13
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { noinline nounwind readnone uwtable willreturn \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nosync nounwind readnone speculatable willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.ident = !{!7}

!0 = !{i32 7, !\"Dwarf Version\", i32 5}
!1 = !{i32 2, !\"Debug Info Version\", i32 3}
!2 = !{i32 1, !\"wchar_size\", i32 4}
!3 = !{i32 7, !\"PIC Level\", i32 2}
!4 = !{i32 7, !\"PIE Level\", i32 2}
!5 = !{i32 7, !\"uwtable\", i32 1}
!6 = !{i32 7, !\"frame-pointer\", i32 2}
!7 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libfixmath20

section
variable [Who]

def sx (a : BitVec 32) : BitVec 64 := a.signExtend 64
def zx (f : BitVec 32) : BitVec 64 := f.setWidth 64

/-- The result of the fixed `fix16_lerp32`. -/
def fixedResult (a b f : BitVec 32) : BitVec 32 :=
  ((sx a * (4294967296#64 - zx f) + sx b * zx f).sshiftRight 32).setWidth 32

/-- The four `nsw` flags of the fixed version do not fire. -/
def NoOv (a b f : BitVec 32) : Prop :=
  (4294967296#64).ssubOverflow (zx f) = false ∧
  (sx a).smulOverflow (4294967296#64 - zx f) = false ∧
  (sx b).smulOverflow (zx f) = false ∧
  (sx a * (4294967296#64 - zx f)).saddOverflow (sx b * zx f) = false

def args (a b f : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b), .int 32 (.val f)]

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

end

section
variable {w : Who}

/-- **The fixed body, keeping the caller's state**: from inside the call from `s₀`, under the
`nsw` side conditions, it returns `fixedResult a b f` and gives the caller its state back. -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId) (a b f : BitVec 32) (h : NoOv a b f)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, (args a b f).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult a b f))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]
  vcs_eq 1
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [sx, zx] at h1 h2 h3 h4
  llvm_simp [h1, h2, h3, h4, fixedResult, sx, zx, IBinOp.shiftOOR]

/-- **The call contract over owned memory**, in any containing module: from a caller state `s₀`
where `g` is not active, under the `nsw` side conditions, the call returns `fixedResult a b f` and
gives the caller its state back (`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b f : BitVec 32) (h : NoOv a b f) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b f, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult a b f))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))), trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact fixed_body_kept _ mdl g a b f h _

/-- Total correctness under the `nsw` side conditions, in any containing module and caller
context where the callee is not active and the memory is well formed. The integer-only body
preserves the caller's state. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b f : BitVec 32) (h : NoOv a b f) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b f, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (fixedResult a b f))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg a b f h tys s₀)

/-- At `f = 0` the flags do not fire, for every `a`, `b`. -/
theorem noOv_f0 (a b : BitVec 32) : NoOv a b 0 := by
  simp only [NoOv, sx, zx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 60 })

/-! ### UB-freedom on every input

Three flags are discharged by `bv_decide` (every call here with a 60 s SAT timeout: `ov_mul_a`
takes about 8 s alone, near the 10 s default, and timed out under parallel builds). The `add nsw`
of the two 64-bit products times out in the SAT solver; it holds because `a·(2³² − f) + b·f` is a convex combination of `a·2³²` and
`b·2³²` (weights `2³² − f ≥ 1` and `f ≥ 0`), proved on `toInt`. -/

theorem ov_sub (f : BitVec 32) : (4294967296#64).ssubOverflow (f.setWidth 64) = false := by
  bv_decide (config := { timeout := 60 })
theorem ov_mul_a (a f : BitVec 32) :
    (a.signExtend 64).smulOverflow (4294967296#64 - f.setWidth 64) = false := by
  bv_decide (config := { timeout := 60 })
theorem ov_mul_b (b f : BitVec 32) : (b.signExtend 64).smulOverflow (f.setWidth 64) = false := by
  bv_decide (config := { timeout := 60 })

theorem ov_add (a b f : BitVec 32) :
    (a.signExtend 64 * (4294967296#64 - f.setWidth 64)).saddOverflow
      (b.signExtend 64 * f.setWidth 64) = false := by
  have h1 : ¬ (4294967296#64).ssubOverflow (f.setWidth 64) := by simp [ov_sub]
  have h2 : ¬ (a.signExtend 64).smulOverflow (4294967296#64 - f.setWidth 64) := by simp [ov_mul_a]
  have h3 : ¬ (b.signExtend 64).smulOverflow (f.setWidth 64) := by simp [ov_mul_b]
  simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  rw [BitVec.toInt_mul_of_not_smulOverflow h2, BitVec.toInt_mul_of_not_smulOverflow h3,
    BitVec.toInt_sub_of_not_ssubOverflow h1]
  have ha : (a.signExtend 64).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hb : (b.signExtend 64).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hf : (f.setWidth 64).toInt = (f.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp [BitVec.toNat_setWidth] <;> omega
  have hc : (4294967296#64).toInt = 4294967296 := by decide
  rw [ha, hb, hf, hc]
  have hA1 := BitVec.le_toInt a
  have hA2 := BitVec.toInt_lt (x := a)
  have hB1 := BitVec.le_toInt b
  have hB2 := BitVec.toInt_lt (x := b)
  have hF := f.isLt
  simp only [show (2 : Int) ^ (32 - 1) = 2147483648 by decide] at hA1 hA2 hB1 hB2
  have hW : (0 : Int) ≤ 4294967296 - (f.toNat : Int) := by omega
  have hF0 : (0 : Int) ≤ (f.toNat : Int) := by omega
  have u1 := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2147483647 by omega) hW
  have u2 := Int.mul_le_mul_of_nonneg_right (show b.toInt ≤ 2147483647 by omega) hF0
  have l1 := Int.mul_le_mul_of_nonneg_right (show -2147483648 ≤ a.toInt by omega) hW
  have l2 := Int.mul_le_mul_of_nonneg_right (show -2147483648 ≤ b.toInt by omega) hF0
  simp only [show (2 : Int) ^ (64 - 1) = 9223372036854775808 by decide]
  constructor <;> omega

theorem noOv_all (a b f : BitVec 32) : NoOv a b f :=
  ⟨ov_sub f, ov_mul_a a f, ov_mul_b b f, ov_add a b f⟩

/-- **The fixed `fix16_lerp32`, total correctness on every input**: no UB, termination, and the
value `fixedResult a b f`. -/
theorem fixed_total (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b f : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b f, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (fixedResult a b f))) ∧ St.Kept s₀ s; ET⦄ :=
  fixed_spec mdl g hg a b f (noOv_all a b f) tys s₀

/-- **The case's property** (fixed): for `f = 0` and `0 ≤ a, b < 2³¹`, no UB, termination, and
the result `a`, preserving arbitrary caller state. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b : BitVec 32) (_ha : a.toNat < 2 ^ 31) (_hb : b.toNat < 2 ^ 31)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b 0, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val a)) ∧ St.Kept s₀ s; ET⦄ := by
  have hr : fixedResult a b 0 = a := by
    clear mdl g hg tys s₀
    simp only [fixedResult, sx, zx]; bv_decide (config := { timeout := 60 })
  have := fixed_spec (w := w) mdl g hg a b 0 (noOv_f0 a b) tys s₀
  rw [hr] at this
  exact this

/-- The total contract at a call site, without unfolding the callee's body. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b f : BitVec 32) (h : NoOv a b f) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b f, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val (fixedResult a b f)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg a b f h tys s₀) Q EU

/-- The identity property at a call site, retaining the original input bounds. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b 0, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val a))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg a b ha hb tys s₀) Q EU

/-- The identity call rule keeps the contents, activation and nonempty frame stack of a live
caller with a well-formed memory, with the compiled callee installed at slot 1 of a containing
module. -/
example (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) (s₀ : St)
    (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = enterSt {} 0 {} s₀ ∧ 1 ∉ s.active⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, args a b 0, [.int 32, .int 32, .int 32], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val a)) ∧
      s.mem.contents = s₀.mem.contents ∧ s.active = 0 :: s₀.active ∧
      s.mem.frames ≠ []; ET⦄ := by
  refine ⟨fun o s hist ⟨hs, hact⟩ => ?_⟩
  have hC := fixed_property_call (w := w) { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] } 1 rfl
    a b ha hb [.int 32, .int 32, .int 32]
  apply (hC _ (fun _ _ _ => False)).le_wp o s hist
  simp only [meet_apply_3]
  subst hs
  refine ⟨⟨hact, Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)⟩, fun s' h' hk => ?_⟩
  exact ⟨trivial, hk.contents, hk.active, by simp [hk.frames]⟩

/-! ### The native contracts apply at a concrete state

The fixed body inside the call from the empty state (`s₁`, one frame pushed), and the call from
the empty state, meet their preconditions with a well-formed memory. -/

example (a b f : BitVec 32) (call : CallTarget → M Ret) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 a b f (noOv_all a b f) call) s₁ := by
  concrete_applies

example (a b f : BitVec 32) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl a b f (noOv_all a b f) [] stEmpty) stEmpty := by
  concrete_applies

end

/-! ## The buggy `fix16_lerp32`: the weight of `a` is `(u32)(0 - f)` -/

end BenchProofs.B1.Libfixmath20


-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libfixmath20.buggy "; ModuleID = 'libfixmath-pr-20__buggy.ll'
source_filename = \"libfixmath/fix16.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind readnone uwtable willreturn
define dso_local i32 @fix16_lerp32(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 {
  %4 = sext i32 %0 to i64
  %5 = sub i32 0, %2
  %6 = zext i32 %5 to i64
  %7 = mul nsw i64 %4, %6
  %8 = sext i32 %1 to i64
  %9 = zext i32 %2 to i64
  %10 = mul nsw i64 %8, %9
  %11 = add nsw i64 %7, %10
  %12 = ashr i64 %11, 32
  %13 = trunc i64 %12 to i32
  ret i32 %13
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { noinline nounwind readnone uwtable willreturn \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nosync nounwind readnone speculatable willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.ident = !{!7}

!0 = !{i32 7, !\"Dwarf Version\", i32 5}
!1 = !{i32 2, !\"Debug Info Version\", i32 3}
!2 = !{i32 1, !\"wchar_size\", i32 4}
!3 = !{i32 7, !\"PIC Level\", i32 2}
!4 = !{i32 7, !\"PIE Level\", i32 2}
!5 = !{i32 7, !\"uwtable\", i32 1}
!6 = !{i32 7, !\"frame-pointer\", i32 2}
!7 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libfixmath20

variable {w : Who}

def buggyResult (a b f : BitVec 32) : BitVec 32 :=
  ((sx a * zx (0#32 - f) + sx b * zx f).sshiftRight 32).setWidth 32

def NoOvB (a b f : BitVec 32) : Prop :=
  (sx a).smulOverflow (zx (0#32 - f)) = false ∧
  (sx b).smulOverflow (zx f) = false ∧
  (sx a * zx (0#32 - f)).saddOverflow (sx b * zx f) = false

/-- The buggy body over owned memory, under its `nsw` side conditions. -/
theorem buggy_body (a b f : BitVec 32) (h : NoOvB a b f) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, (args a b f).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (buggyResult a b f))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨h2, h3, h4⟩ := h
  simp only [sx, zx] at h2 h3 h4
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen using h2, h3, h4
  vcs_eq 1
  llvm_simp [buggyResult, sx, zx, IBinOp.shiftOOR]

/-- The buggy call over owned memory, from a state with nothing active, under its `nsw` side
conditions. -/
theorem buggy_spec_local (a b f : BitVec 32) (h : NoOvB a b f) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, args a b f, [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (buggyResult a b f))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) buggy.get_f0 rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]),
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))), trivial⟩)
    fun _ _ => (buggy_body a b f h _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `fix16_lerp32`, total correctness** under its `nsw` side conditions. -/
theorem buggy_spec (a b f : BitVec 32) (h : NoOvB a b f) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args a b f, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (buggyResult a b f))); ET⦄ := by
  llvm_from_native (buggy_spec_local a b f h)

theorem noOvB_f0 (a b : BitVec 32) : NoOvB a b 0 := by
  simp only [NoOvB, sx, zx]; refine ⟨?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 60 })

theorem buggyResult_f0 (a b : BitVec 32) : buggyResult a b 0 = 0 := by
  simp only [buggyResult, sx, zx]; bv_decide (config := { timeout := 60 })

/-- At `f = 0` the buggy function returns `0` for every `a`, `b`, without UB. -/
theorem buggy_f0 (a b : BitVec 32) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args a b 0, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val 0)); ET⦄ := by
  have := buggy_spec (w := w) a b 0 (noOvB_f0 a b)
  rw [buggyResult_f0] at this
  exact this

/-- **The case's property fails for the buggy function**: `lerp(1.0, 2.0, 0)` returns `0`, not
`1.0 = 65536`. -/
theorem buggy_violates_property :
    ¬ (∀ a b : BitVec 32, a.toNat < 2 ^ 31 → b.toNat < 2 ^ 31 →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, args a b 0, [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 32 (.val a)); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local 65536 131072 0 (noOvB_f0 _ _)) (H 65536 131072 (by decide) (by decide))
  rw [buggyResult_f0] at this
  simp at this

/-! ### The native contracts apply at a concrete state -/

example (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) a b 0 (noOvB_f0 a b) call) s₁ := by
  concrete_applies

example (a b : BitVec 32) :
    Applies (buggy_spec_local (w := w) a b 0 (noOvB_f0 a b)) stEmpty := by
  concrete_applies

end BenchProofs.B1.Libfixmath20
