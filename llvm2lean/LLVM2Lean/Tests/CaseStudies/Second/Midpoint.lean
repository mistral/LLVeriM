import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Second proof of `midpoint` (family F1, `mid_spec` at `-O2`), independent of `LLVM2Lean/Tests/CaseStudies/F1`

```c
__attribute__((noinline)) int mid(int a, int b) { return (a & b) + ((a ^ b) >> 1); }
```

`bench/cases/f1/ll/midpoint.O2.ll` (clang 23.1.5, `-O2`), card
`bench/cases/f1/midpoint.yaml`. `mid` (`f0`) is one block: `and`, `xor`, `ashr 1`, `add nsw`.

The body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
on its one block (`LTriple.runBM_one`), giving the caller its state back at the `ret`
(`mid_body_kept`); the call from the body by the entry rule of a function that roots no argument
(`mid_spec_local`). The whole-state contract `mid_spec` follows through `IR/Own/Bridge.lean`, with
`Mem.Wf` at the call.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B1 (stEmpty s₁)
open BenchProofs.OwnTests.Concrete (Applies)

namespace CaseStudies.Second.Midpoint

ll_def midMod "
; ModuleID = 'src/midpoint.c'
source_filename = \"src/midpoint.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [10 x i8] c\"%d %d %d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @mid(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %and = and i32 %b, %a
  %xor = xor i32 %b, %a
  %shr = ashr i32 %xor, 1
  %add = add nsw i32 %shr, %and
  ret i32 %add
}

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @mid(i32 noundef 2147483647, i32 noundef 2147483645)
  %call1 = tail call i32 @mid(i32 noundef -7, i32 noundef 2)
  %call2 = tail call i32 @mid(i32 noundef -2147483648, i32 noundef -2147483648)
  %call3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call1, i32 noundef %call2)
  %call4 = tail call i32 @mid(i32 noundef 10, i32 noundef 20)
  ret i32 %call4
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

/-- The arguments of a call of `mid`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The specification: `floor((a + b) / 2)` over the integers, at width 32 (`Int` division is
Euclidean, so it rounds down for the divisor 2). -/
def midSpec (a b : BitVec 32) : BitVec 32 := BitVec.ofInt 32 ((a.toInt + b.toInt) / 2)

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (midSpec a b))) ∧ St.Kept s₀ s

end

section
variable {w : Who}

/-- The `add nsw` does not overflow: `(a ^ b) >> 1` and `a & b` have a sum between `a` and `b`. -/
theorem mid_no_overflow (a b : BitVec 32) :
    ((b ^^^ a).sshiftRight 1).saddOverflow (b &&& a) = false := by
  bv_decide

/-- The implementation is the specification: computed in 33 bits (`bv_decide`), the sum does not
overflow, and `ashr` by 1 is the floor of the halving (`Int.shiftRight_eq_div_pow`). -/
theorem mid_eq (a b : BitVec 32) : (b ^^^ a).sshiftRight 1 + (b &&& a) = midSpec a b := by
  have h33 : (b ^^^ a).sshiftRight 1 + (b &&& a) =
      ((a.signExtend 33 + b.signExtend 33).sshiftRight 1).signExtend 32 := by bv_decide
  have hno : (a.signExtend 33).saddOverflow (b.signExtend 33) = false := by bv_decide
  rw [h33, midSpec, BitVec.signExtend, BitVec.toInt_sshiftRight,
    BitVec.toInt_add_of_not_saddOverflow (by simp [hno]),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega),
    Int.shiftRight_eq_div_pow]
  rfl

/-- The specification does not wrap: its value as a signed integer is `floor((a + b) / 2)`. -/
theorem midSpec_toInt (a b : BitVec 32) : (midSpec a b).toInt = (a.toInt + b.toInt) / 2 := by
  have ha : a.toInt < 2 ^ 31 := BitVec.toInt_lt
  have ha' : -2 ^ 31 ≤ a.toInt := BitVec.le_toInt a
  have hb : b.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hb' : -2 ^ 31 ≤ b.toInt := BitVec.le_toInt b
  rw [midSpec, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> simp <;> omega

/-- The card's four calls (`expected.ir`): 2147483646, -3, INT_MIN and 15. -/
theorem midSpec_card : midSpec 2147483647#32 2147483645#32 = 2147483646#32 ∧
    midSpec (-7#32) 2#32 = -3#32 ∧ midSpec (-2147483648#32) (-2147483648#32) = -2147483648#32 ∧
    midSpec 10#32 20#32 = 15#32 := by
  decide

/-- **`mid`'s body over owned memory, keeping the caller's state**: from inside the call from
`s₀`, it returns `midSpec a b` and gives the caller its state back. -/
theorem mid_body_kept (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g midMod.f0) (0, (args a b).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r) (fun v o s h r => Post a b s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hno := mid_no_overflow a b
  have he := mid_eq a b
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen [hno, he] specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]
  vcs_eq 0

/-- **`mid`'s call over owned memory**, in any module whose function `g` is this `mid`: from a
caller state `s₀` where `mid` is not active, the call returns `midSpec a b` and gives the caller
its state back; any owned memory passes it. -/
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

/-- **`mid`, total correctness at `-O2`** (`mid_spec`): in any module whose function `g` is this
`mid`, from any caller state where `mid` is not active and the memory is well formed, the call
returns `floor((a + b) / 2)` at width 32 (`midSpec`, whose signed value is exactly that:
`midSpec_toInt`), keeps the caller's state, and has no UB, no `unsupported` outcome and no
divergence (`ET`). -/
theorem mid_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some midMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ := by
  llvm_from_native (mid_spec_local mdl g hg a b tys s₀)

/-- **Witness**: the hypotheses can hold. In `midMod` itself `mid` is function 0, and
the empty state has no active function and a well-formed memory. -/
theorem mid_pre_empty :
    midMod.funcs[0]? = some midMod.f0 ∧ stEmpty = stEmpty ∧ 0 ∉ stEmpty.active ∧
      stEmpty.mem.Wf :=
  ⟨rfl, rfl, by simp [stEmpty], Mem.Wf.empty⟩

/-! ### The native contracts apply at a concrete state

The body inside the call from the empty state (one frame pushed), and the call from the empty
state. -/

example (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (mid_body_kept (w := w) stEmpty midMod 0 a b call) s₁ := by
  concrete_applies

example (a b : BitVec 32) : Applies (mid_spec_local (w := w) midMod 0 rfl a b [] stEmpty) stEmpty := by
  concrete_applies

end

end CaseStudies.Second.Midpoint
