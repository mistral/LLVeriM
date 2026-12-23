import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Spec.Float
import LLVM2Lean.Tests.CaseStudies.Kit.FloatConv.Spec
import Std.Tactic.Do

/-!
# F6 `newton_sqrt`: the module and the definitions of its card's statements (`-O1`)

```c
__attribute__((noinline)) double newton_sqrt(double a) {
  if (a <= 0.0) return 0.0;
  double x = a > 1.0 ? a : 1.0;
  for (int i = 0; i < 64; ++i) {
    double next = 0.5 * (x + a / x);
    if (next == x) break;
    x = next;
  }
  return x;
}
```

`bench/cases/f6/ll/newton_sqrt.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f6/newton_sqrt.yaml`. Functions: 0 `@newton_sqrt`, 1 `@main`. The loop on the bits
`newton` is the statements' value. The proof over owned memory is
`LLVM2Lean/Tests/CaseStudies/Ported/F6/NewtonSqrt.lean`; the card's statements are `LLVM2Lean/Tests/CaseStudies/F6/NewtonSqrt.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F6.NewtonSqrt

ll_def nsMod "; ModuleID = 'src/newton_sqrt.c'
source_filename = \"src/newton_sqrt.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [10 x i8] c\"%g %u %u\\0A\\00\", align 1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local double @newton_sqrt(double noundef %a) local_unnamed_addr #0 {
entry:
  %cmp = fcmp ugt double %a, 0.000000e+00
  br i1 %cmp, label %if.end, label %return

if.end:                                           ; preds = %entry
  %cmp1 = fcmp ogt double %a, 1.000000e+00
  %cond = select i1 %cmp1, double %a, double 1.000000e+00
  br label %for.body

for.body:                                         ; preds = %for.body, %if.end
  %i.018 = phi i32 [ 0, %if.end ], [ %inc, %for.body ]
  %x.017 = phi double [ %cond, %if.end ], [ %mul.x.0, %for.body ]
  %div = fdiv double %a, %x.017
  %add = fadd double %x.017, %div
  %mul = fmul double %add, 5.000000e-01
  %cmp3 = fcmp oeq double %mul, %x.017
  %mul.x.0 = select i1 %cmp3, double %x.017, double %mul
  %inc = add nuw nsw i32 %i.018, 1
  %exitcond.not = icmp eq i32 %inc, 64
  %or.cond = select i1 %cmp3, i1 true, i1 %exitcond.not
  br i1 %or.cond, label %return, label %for.body, !llvm.loop !9

return:                                           ; preds = %for.body, %entry
  %retval.0 = phi double [ 0.000000e+00, %entry ], [ %mul.x.0, %for.body ]
  ret double %retval.0
}

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call double @newton_sqrt(double noundef 2.000000e+00)
  %call1 = tail call double @newton_sqrt(double noundef 9.000000e+00)
  %call2 = tail call double @newton_sqrt(double noundef 1.000000e+10)
  %call3 = tail call double @newton_sqrt(double noundef 2.500000e-01)
  %0 = bitcast double %call to i64
  %shr.i = lshr i64 %0, 32
  %conv.i = trunc nuw i64 %shr.i to i32
  %conv1.i = trunc i64 %0 to i32
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call, i32 noundef %conv.i, i32 noundef %conv1.i)
  %1 = bitcast double %call1 to i64
  %shr.i6 = lshr i64 %1, 32
  %conv.i7 = trunc nuw i64 %shr.i6 to i32
  %conv1.i8 = trunc i64 %1 to i32
  %call.i9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call1, i32 noundef %conv.i7, i32 noundef %conv1.i8)
  %2 = bitcast double %call2 to i64
  %shr.i10 = lshr i64 %2, 32
  %conv.i11 = trunc nuw i64 %shr.i10 to i32
  %conv1.i12 = trunc i64 %2 to i32
  %call.i13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call2, i32 noundef %conv.i11, i32 noundef %conv1.i12)
  %3 = bitcast double %call3 to i64
  %shr.i14 = lshr i64 %3, 32
  %conv.i15 = trunc nuw i64 %shr.i14 to i32
  %conv1.i16 = trunc i64 %3 to i32
  %call.i17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call3, i32 noundef %conv.i15, i32 noundef %conv1.i16)
  %div = fdiv double %call2, 1.000000e+05
  %add = fadd double %call1, %div
  %conv = fptosi double %add to i32
  ret i32 %conv
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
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
!9 = distinct !{!9, !10, !11}
!10 = !{!\"llvm.loop.mustprogress\"}
!11 = !{!\"llvm.loop.unroll.disable\"}
"

/-! ## The loop on the bits -/

/-- LLVM2Lean's NaN default (`SemCfg`'s `fp`, `{}`). -/
abbrev nd : NanDefault := ({} : SemCfg).fp.nan

/-- `0.5`, `1.0` and `0.0` as the `.ll` spells them (`bitcast` of the `i64` bits). -/
abbrev half : BitVec 64 := 0x3FE0000000000000#64
abbrev one : BitVec 64 := 0x3FF0000000000000#64

/-- One step, `0.5 * (x + a / x)` as the `.ll` computes it (`fdiv`, `fadd`, `fmul` by `0.5`): the
bits, or `none` when a result is a NaN. -/
def step (a x : BitVec 64) : Option (BitVec 64) :=
  match FBinOp.fdiv.bits nd .double a x with
  | .bits d => match FBinOp.fadd.bits nd .double x d with
    | .bits t => match FBinOp.fmul.bits nd .double t half with
      | .bits m => some m
      | _ => none
    | _ => none
  | _ => none

/-- The loop from `x` with `k` iterations left: stop at `x` when the step gives `x` back
(`fcmp oeq`), at the step's value when the 64th iteration ends. -/
def go (a : BitVec 64) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, x => some x
  | k + 1, x => match step a x with
    | some m => if FCmpPred.oeq.bits .double m x then some x else if k = 0 then some m else go a k m
    | none => none

/-- `newton_sqrt` on the bits: `0.0` unless `a > 0` or `a` is a NaN (`fcmp ugt`); the start is
`a` when `a > 1` (`fcmp ogt`), else `1.0`. -/
def newton (a : BitVec 64) : Option (BitVec 64) :=
  if FCmpPred.ugt.bits .double a 0#64 then
    go a 64 (if FCmpPred.ogt.bits .double a one then a else one)
  else some 0

section
variable [Who]

/-- The arguments of a call of `newton_sqrt`. -/
def args (a : BitVec 64) : List Val := [.int 64 (.val a)]

/-- The result `r`, the caller's state kept. -/
abbrev Post (r : BitVec 64) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun v _ s _ => v = .ret (.int 64 (.val r)) ∧ St.Kept s₀ s

end

end CaseStudies.F6.NewtonSqrt
