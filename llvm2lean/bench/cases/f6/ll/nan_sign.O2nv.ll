; ModuleID = 'src/nan_sign.c'
source_filename = "src/nan_sign.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @make_nan(double noundef %z) local_unnamed_addr #0 {
entry:
  %div = fdiv double %z, %z
  ret double %div
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @add_one(double noundef %x) local_unnamed_addr #0 {
entry:
  %add = fadd double %x, 1.000000e+00
  ret double %add
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i64 @bits_of(double noundef %x) local_unnamed_addr #0 {
entry:
  %0 = bitcast double %x to i64
  ret i64 %0
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 4) i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #1 {
entry:
  %sub = add nsw i32 %argc, -1
  %conv = sitofp i32 %sub to double
  %call = tail call double @make_nan(double noundef %conv)
  %call1 = tail call i64 @bits_of(double noundef %call)
  %fneg = fneg double %call
  %call3 = tail call i64 @bits_of(double noundef %fneg)
  %0 = sext i32 %argc to i64
  %add = add nsw i64 %0, 9221120237041095219
  %1 = bitcast i64 %add to double
  %call8 = tail call double @add_one(double noundef %1)
  %call9 = tail call i64 @bits_of(double noundef %call8)
  %and = and i64 %call9, 4503599627370495
  %cmp = icmp eq i64 %and, 2251799813689908
  %conv10 = zext i1 %cmp to i32
  %cmp11 = icmp eq i64 %and, 2251799813685248
  %conv12 = zext i1 %cmp11 to i32
  %shr22 = xor i64 %call3, %call1
  %xor21 = lshr i64 %shr22, 63
  %xor = trunc nuw nsw i64 %xor21 to i32
  %add13 = add nuw nsw i32 %conv10, %conv12
  %call14 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %xor, i32 noundef %add13)
  %sh.diff = lshr i64 %call1, 62
  %tr.sh.diff = trunc nuw nsw i64 %sh.diff to i32
  %mul = and i32 %tr.sh.diff, 2
  %add15 = or disjoint i32 %mul, %conv10
  ret i32 %add15
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
