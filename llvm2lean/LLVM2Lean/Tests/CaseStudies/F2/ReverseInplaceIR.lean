import LLVM2Lean.Tests.Bench.B2.AddAll
import Std.Tactic.Do

/-!
# F2 `reverse_inplace`: the module and the definitions of its card's statements (`-O1`)

```c
__attribute__((noinline)) void reverse(int *a, unsigned n) {
  if (n == 0) return;
  unsigned i = 0, j = n - 1;
  while (i < j) { int t = a[i]; a[i] = a[j]; a[j] = t; i++; j--; }
}
```

`bench/cases/f2/ll/reverse_inplace.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f2/reverse_inplace.yaml`. Labels of `reverse` (`f0`): 0 `%entry`,
1 `%while.body.preheader`, 2 `%while.body`, 3 `%return`. The card's statements are
`LLVM2Lean/Tests/CaseStudies/F2/ReverseInplace.lean`; the proof of `reverse`, over owned memory, is
`LLVM2Lean/Tests/CaseStudies/Ported/F2/ReverseInplace.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F2.ReverseInplace

ll_def revMod "; ModuleID = 'src/reverse_inplace.c'
source_filename = \"src/reverse_inplace.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@__const.main.a = private unnamed_addr constant [5 x i32] [i32 1, i32 2, i32 3, i32 4, i32 5], align 16
@__const.main.b = private unnamed_addr constant [4 x i32] [i32 10, i32 20, i32 30, i32 40], align 16

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @reverse(ptr nofree noundef captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %or.cond = icmp ugt i32 %n, 1
  br i1 %or.cond, label %while.body.preheader, label %return

while.body.preheader:                             ; preds = %entry
  %j.018 = add i32 %n, -1
  %0 = zext i32 %j.018 to i64
  br label %while.body

while.body:                                       ; preds = %while.body.preheader, %while.body
  %indvars.iv22 = phi i64 [ 0, %while.body.preheader ], [ %indvars.iv.next23, %while.body ]
  %indvars.iv = phi i64 [ %0, %while.body.preheader ], [ %indvars.iv.next, %while.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv22
  %1 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %arrayidx3 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %2 = load i32, ptr %arrayidx3, align 4, !tbaa !9
  store i32 %2, ptr %arrayidx, align 4, !tbaa !9
  store i32 %1, ptr %arrayidx3, align 4, !tbaa !9
  %indvars.iv.next23 = add nuw nsw i64 %indvars.iv22, 1
  %indvars.iv.next = add nsw i64 %indvars.iv, -1
  %3 = and i64 %indvars.iv.next, 4294967295
  %cmp1 = icmp samesign ult i64 %indvars.iv.next23, %3
  br i1 %cmp1, label %while.body, label %return, !llvm.loop !10

return:                                           ; preds = %while.body, %entry
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %a = alloca [5 x i32], align 16
  %b = alloca [4 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #3
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(20) %a, ptr noundef nonnull align 16 dereferenceable(20) @__const.main.a, i64 20, i1 false)
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #3
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(16) %b, ptr noundef nonnull align 16 dereferenceable(16) @__const.main.b, i64 16, i1 false)
  call void @reverse(ptr noundef nonnull %a, i32 noundef 5)
  call void @reverse(ptr noundef nonnull %b, i32 noundef 4)
  call void @reverse(ptr noundef nonnull %a, i32 noundef 0)
  br label %for.body

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %s.025 = phi i32 [ 0, %entry ], [ %add3, %for.body ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %1 = trunc nuw nsw i64 %indvars.iv.next to i32
  %mul = mul nsw i32 %0, %1
  %add3 = add nsw i32 %mul, %s.025
  %exitcond.not = icmp eq i64 %indvars.iv.next, 5
  br i1 %exitcond.not, label %for.body8, label %for.body, !llvm.loop !13

for.cond.cleanup7:                                ; preds = %for.body8
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #3
  ret i32 %add13

for.body8:                                        ; preds = %for.body, %for.body8
  %indvars.iv30 = phi i64 [ %indvars.iv.next31, %for.body8 ], [ 0, %for.body ]
  %s.127 = phi i32 [ %add13, %for.body8 ], [ %add3, %for.body ]
  %indvars.iv.next31 = add nuw nsw i64 %indvars.iv30, 1
  %arrayidx11 = getelementptr inbounds nuw [4 x i8], ptr %b, i64 %indvars.iv30
  %2 = load i32, ptr %arrayidx11, align 4, !tbaa !9
  %3 = trunc nuw nsw i64 %indvars.iv.next31 to i32
  %mul12 = mul nsw i32 %2, %3
  %add13 = add nsw i32 %mul12, %s.127
  %exitcond33.not = icmp eq i64 %indvars.iv.next31, 4
  br i1 %exitcond33.not, label %for.cond.cleanup7, label %for.body8, !llvm.loop !14
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nounwind }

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
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
!13 = distinct !{!13, !11, !12}
!14 = distinct !{!14, !11, !12}
"

section
variable [Who]

/-- The array after `i` swaps: positions below `i` and from `|xs| - i` on hold the reversed
array, the middle the original. -/
def rv (xs : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  xs.mapIdx fun k x => if k < i ∨ xs.length ≤ k + i then xs.reverse.getD k 0 else x

end

end CaseStudies.F2.ReverseInplace
