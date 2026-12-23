; ModuleID = 'src/rt.c'
source_filename = "src/rt.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__jmp_buf_tag = type { [8 x i64], i32, %struct.__sigset_t }
%struct.__sigset_t = type { [16 x i64] }

@b = internal global [1 x %struct.__jmp_buf_tag] zeroinitializer, align 16
@str = private unnamed_addr constant [10 x i8] c"third v=1\00", align 1
@str.4 = private unnamed_addr constant [11 x i8] c"second v=5\00", align 1
@str.5 = private unnamed_addr constant [6 x i8] c"first\00", align 1
@str.6 = private unnamed_addr constant [11 x i8] c"unexpected\00", align 1

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 2) i32 @main() local_unnamed_addr #0 {
  %1 = call i32 @_setjmp(ptr noundef nonnull @b) #5
  switch i32 %1, label %6 [
    i32 0, label %2
    i32 5, label %4
    i32 1, label %7
  ]

2:                                                ; preds = %0
  %3 = call i32 @puts(ptr nonnull dereferenceable(1) @str.5)
  call fastcc void @thrower(i32 noundef 5)
  unreachable

4:                                                ; preds = %0
  %5 = call i32 @puts(ptr nonnull dereferenceable(1) @str.4)
  call fastcc void @thrower(i32 noundef 0)
  unreachable

6:                                                ; preds = %0
  br label %7

7:                                                ; preds = %0, %6
  %8 = phi ptr [ @str.6, %6 ], [ @str, %0 ]
  %9 = phi i32 [ 1, %6 ], [ 0, %0 ]
  %10 = call i32 @puts(ptr nonnull dereferenceable(1) %8)
  ret i32 %9
}

; Function Attrs: nounwind returns_twice
declare i32 @_setjmp(ptr noundef) local_unnamed_addr #1

; Function Attrs: noinline noreturn nounwind uwtable
define internal fastcc void @thrower(i32 noundef range(i32 0, 6) %0) unnamed_addr #2 {
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef %0) #6
  unreachable
}

; Function Attrs: noreturn nounwind
declare void @longjmp(ptr noundef, i32 noundef) local_unnamed_addr #3

; Function Attrs: nofree nounwind
declare noundef i32 @puts(ptr noundef readonly captures(none)) local_unnamed_addr #4

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind returns_twice "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noinline noreturn nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind }
attributes #5 = { nounwind returns_twice }
attributes #6 = { noreturn nounwind }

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
