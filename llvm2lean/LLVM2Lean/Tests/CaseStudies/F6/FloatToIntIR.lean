import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Spec.Float
import LLVM2Lean.Tests.CaseStudies.Kit.FloatConv.Float
import Std.Tactic.Do

/-!
# F6 `float_to_int`: the module and the definitions of its card's statements (`-O1`)

```c
__attribute__((noinline)) int to_i32(double x) { return (int)x; }
```

`bench/cases/f6/ll/float_to_int.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f6/float_to_int.yaml`. Functions: 0 `@to_i32`, 1 `@to_u32`, 2 `@to_i8`, 3 `@main`.
The proof over owned memory is `LLVM2Lean/Tests/CaseStudies/Ported/F6/FloatToInt.lean`; the card's statements are
`LLVM2Lean/Tests/CaseStudies/F6/FloatToInt.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.FloatConv

namespace CaseStudies.F6.FloatToInt

ll_def ftiMod "; ModuleID = 'src/float_to_int.c'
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

/-- The rational value of a double, `(negative, n, d)` for `±n/d` (`FVM.IEEEFloat.toRat?`); `none` for
a NaN or an infinity. -/
abbrev ratOf (x : BitVec 64) : Option (Bool × Nat × Nat) :=
  FVM.IEEEFloat.toRat? FTy.double.fmt (FP.core .double x)

/-- `x` truncated toward zero (`0` for a NaN or an infinity, never used there). -/
def trunc (x : BitVec 64) : Int := match ratOf x with | some q => truncQ q | none => 0

/-- The card's precondition, `-2^31 - 1 < x < 2^31` on the value of a finite `x`. -/
def InI32 (x : BitVec 64) : Prop :=
  ∃ ng n d, ratOf x = some (ng, n, d) ∧ (if ng then n < (2 ^ 31 + 1) * d else n < 2 ^ 31 * d)

/-- What `fptosi double %x to i32` computes (`Spec.fptosi_double`). -/
def toI32 (x : BitVec 64) : PVal 32 :=
  match FP.fptoi true 32 .double x with
  | some r => .val r
  | none => .poison

section
variable [Who]

/-- The arguments of a call of `to_i32`. -/
def args (x : BitVec 64) : List Val := [.int 64 (.val x)]

/-- `fptosi`'s result `toI32 x`, the caller's state kept. -/
abbrev Post (x : BitVec 64) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (toI32 x)) ∧ St.Kept s₀ s

end

end CaseStudies.F6.FloatToInt
