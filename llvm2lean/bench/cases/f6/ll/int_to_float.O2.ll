; ModuleID = 'src/int_to_float.c'
source_filename = "src/int_to_float.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @i2d(i64 noundef %x) local_unnamed_addr #0 {
entry:
  %conv = sitofp i64 %x to double
  ret double %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @u2d(i64 noundef %x) local_unnamed_addr #0 {
entry:
  %conv = uitofp i64 %x to double
  ret double %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef float @i2f(i32 noundef %x) local_unnamed_addr #0 {
entry:
  %conv = sitofp i32 %x to float
  ret float %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef float @d2f(double noundef %x) local_unnamed_addr #0 {
entry:
  %conv = fptrunc double %x to float
  ret float %conv
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @f2d(float noundef %x) local_unnamed_addr #0 {
entry:
  %conv = fpext float %x to double
  ret double %conv
}

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call double @i2d(i64 noundef 9007199254740993)
  %0 = bitcast double %call to i64
  %shr.i = lshr i64 %0, 32
  %conv.i = trunc nuw i64 %shr.i to i32
  %conv1.i = trunc i64 %0 to i32
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call, i32 noundef %conv.i, i32 noundef %conv1.i)
  %call1 = tail call double @i2d(i64 noundef 9007199254740995)
  %1 = bitcast double %call1 to i64
  %shr.i14 = lshr i64 %1, 32
  %conv.i15 = trunc nuw i64 %shr.i14 to i32
  %conv1.i16 = trunc i64 %1 to i32
  %call.i17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call1, i32 noundef %conv.i15, i32 noundef %conv1.i16)
  %call2 = tail call double @i2d(i64 noundef -9007199254740995)
  %2 = bitcast double %call2 to i64
  %shr.i18 = lshr i64 %2, 32
  %conv.i19 = trunc nuw i64 %shr.i18 to i32
  %conv1.i20 = trunc i64 %2 to i32
  %call.i21 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call2, i32 noundef %conv.i19, i32 noundef %conv1.i20)
  %call3 = tail call double @u2d(i64 noundef -1)
  %3 = bitcast double %call3 to i64
  %shr.i22 = lshr i64 %3, 32
  %conv.i23 = trunc nuw i64 %shr.i22 to i32
  %conv1.i24 = trunc i64 %3 to i32
  %call.i25 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call3, i32 noundef %conv.i23, i32 noundef %conv1.i24)
  %call4 = tail call float @i2f(i32 noundef 16777217)
  %call5 = tail call double @f2d(float noundef %call4)
  %4 = bitcast double %call5 to i64
  %shr.i26 = lshr i64 %4, 32
  %conv.i27 = trunc nuw i64 %shr.i26 to i32
  %conv1.i28 = trunc i64 %4 to i32
  %call.i29 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call5, i32 noundef %conv.i27, i32 noundef %conv1.i28)
  %call6 = tail call float @d2f(double noundef 1.000000e-01)
  %call7 = tail call double @f2d(float noundef %call6)
  %5 = bitcast double %call7 to i64
  %shr.i30 = lshr i64 %5, 32
  %conv.i31 = trunc nuw i64 %shr.i30 to i32
  %conv1.i32 = trunc i64 %5 to i32
  %call.i33 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call7, i32 noundef %conv.i31, i32 noundef %conv1.i32)
  %call8 = tail call float @d2f(double noundef f0x3696D601AD376AB9)
  %call9 = tail call double @f2d(float noundef %call8)
  %6 = bitcast double %call9 to i64
  %shr.i34 = lshr i64 %6, 32
  %conv.i35 = trunc nuw i64 %shr.i34 to i32
  %conv1.i36 = trunc i64 %6 to i32
  %call.i37 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call9, i32 noundef %conv.i35, i32 noundef %conv1.i36)
  %call10 = tail call float @d2f(double noundef f0x48078287F49C4A1D)
  %call11 = tail call double @f2d(float noundef %call10)
  %7 = bitcast double %call11 to i64
  %shr.i38 = lshr i64 %7, 32
  %conv.i39 = trunc nuw i64 %shr.i38 to i32
  %conv1.i40 = trunc i64 %7 to i32
  %call.i41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call11, i32 noundef %conv.i39, i32 noundef %conv1.i40)
  %call12 = tail call float @d2f(double noundef -0.000000e+00)
  %call13 = tail call double @f2d(float noundef %call12)
  %8 = bitcast double %call13 to i64
  %shr.i42 = lshr i64 %8, 32
  %conv.i43 = trunc nuw i64 %shr.i42 to i32
  %conv1.i44 = trunc i64 %8 to i32
  %call.i45 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call13, i32 noundef %conv.i43, i32 noundef %conv1.i44)
  ret i32 0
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
