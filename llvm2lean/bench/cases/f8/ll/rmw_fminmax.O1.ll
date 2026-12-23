; ModuleID = 'src/rmw_fminmax.c'
source_filename = "src/rmw_fminmax.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@d = dso_local global double 1.000000e+00, align 8
@.str = private unnamed_addr constant [12 x i8] c"fmax %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [12 x i8] c"fmin %d %d\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  %0 = atomicrmw fmax ptr @d, double 2.000000e+00 seq_cst, align 8
  %mul = fmul double %0, 1.000000e+01
  %conv = fptosi double %mul to i32
  %1 = load double, ptr @d, align 8, !tbaa !9
  %mul1 = fmul double %1, 1.000000e+01
  %conv2 = fptosi double %mul1 to i32
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %conv, i32 noundef %conv2)
  %2 = atomicrmw fmin ptr @d, double 5.000000e-01 seq_cst, align 8
  %mul5 = fmul double %2, 1.000000e+01
  %conv6 = fptosi double %mul5 to i32
  %3 = load double, ptr @d, align 8, !tbaa !9
  %mul7 = fmul double %3, 1.000000e+01
  %conv8 = fptosi double %mul7 to i32
  %call9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %conv6, i32 noundef %conv8)
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"double", !7, i64 0}
