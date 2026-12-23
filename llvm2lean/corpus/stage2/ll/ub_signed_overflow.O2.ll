; ModuleID = 'src/ub_signed_overflow.c'
source_filename = "src/ub_signed_overflow.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@big = internal global i32 2147483600, align 4
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %0 = load volatile i32, ptr @big, align 4, !tbaa !9
  %broadcast.splatinsert = insertelement <4 x i32> poison, i32 %0, i64 0
  %broadcast.splat = shufflevector <4 x i32> %broadcast.splatinsert, <4 x i32> poison, <4 x i32> zeroinitializer
  %induction = add nsw <4 x i32> %broadcast.splat, <i32 0, i32 1, i32 2, i32 3>
  %1 = icmp slt <4 x i32> %induction, splat (i32 -5)
  %2 = zext <4 x i1> %1 to <4 x i32>
  %vec.ind.next = add <4 x i32> %broadcast.splat, <i32 8, i32 9, i32 10, i32 11>
  %3 = icmp slt <4 x i32> %vec.ind.next, splat (i32 -5)
  %4 = zext <4 x i1> %3 to <4 x i32>
  %5 = add nuw nsw <4 x i32> %2, %4
  %vec.ind.next.1 = add <4 x i32> %broadcast.splat, <i32 16, i32 17, i32 18, i32 19>
  %6 = icmp slt <4 x i32> %vec.ind.next.1, splat (i32 -5)
  %7 = zext <4 x i1> %6 to <4 x i32>
  %8 = add nuw nsw <4 x i32> %5, %7
  %vec.ind.next.2 = add <4 x i32> %broadcast.splat, <i32 24, i32 25, i32 26, i32 27>
  %9 = icmp slt <4 x i32> %vec.ind.next.2, splat (i32 -5)
  %10 = zext <4 x i1> %9 to <4 x i32>
  %11 = add nuw nsw <4 x i32> %8, %10
  %vec.ind.next.3 = add <4 x i32> %broadcast.splat, <i32 32, i32 33, i32 34, i32 35>
  %12 = icmp slt <4 x i32> %vec.ind.next.3, splat (i32 -5)
  %13 = zext <4 x i1> %12 to <4 x i32>
  %14 = add nuw nsw <4 x i32> %11, %13
  %vec.ind.next.4 = add <4 x i32> %broadcast.splat, <i32 40, i32 41, i32 42, i32 43>
  %15 = icmp slt <4 x i32> %vec.ind.next.4, splat (i32 -5)
  %16 = zext <4 x i1> %15 to <4 x i32>
  %17 = add nuw nsw <4 x i32> %14, %16
  %vec.ind.next.5 = add <4 x i32> %broadcast.splat, <i32 48, i32 49, i32 50, i32 51>
  %18 = icmp slt <4 x i32> %vec.ind.next.5, splat (i32 -5)
  %19 = zext <4 x i1> %18 to <4 x i32>
  %20 = add nuw nsw <4 x i32> %17, %19
  %vec.ind.next.6 = add <4 x i32> %broadcast.splat, <i32 56, i32 57, i32 58, i32 59>
  %21 = icmp slt <4 x i32> %vec.ind.next.6, splat (i32 -5)
  %22 = zext <4 x i1> %21 to <4 x i32>
  %23 = add <4 x i32> %20, %22
  %vec.ind.next.7 = add <4 x i32> %broadcast.splat, <i32 64, i32 65, i32 66, i32 67>
  %24 = icmp slt <4 x i32> %vec.ind.next.7, splat (i32 -5)
  %25 = zext <4 x i1> %24 to <4 x i32>
  %26 = add <4 x i32> %23, %25
  %vec.ind.next.8 = add <4 x i32> %broadcast.splat, <i32 72, i32 73, i32 74, i32 75>
  %27 = icmp slt <4 x i32> %vec.ind.next.8, splat (i32 -5)
  %28 = zext <4 x i1> %27 to <4 x i32>
  %29 = add <4 x i32> %26, %28
  %vec.ind.next.9 = add <4 x i32> %broadcast.splat, <i32 80, i32 81, i32 82, i32 83>
  %30 = icmp slt <4 x i32> %vec.ind.next.9, splat (i32 -5)
  %31 = zext <4 x i1> %30 to <4 x i32>
  %32 = add <4 x i32> %29, %31
  %vec.ind.next.10 = add <4 x i32> %broadcast.splat, <i32 88, i32 89, i32 90, i32 91>
  %33 = icmp slt <4 x i32> %vec.ind.next.10, splat (i32 -5)
  %34 = zext <4 x i1> %33 to <4 x i32>
  %35 = add <4 x i32> %32, %34
  %36 = icmp slt <4 x i32> %induction, splat (i32 -1)
  %37 = zext <4 x i1> %36 to <4 x i32>
  %38 = icmp slt <4 x i32> %vec.ind.next, splat (i32 -1)
  %39 = zext <4 x i1> %38 to <4 x i32>
  %40 = add nuw nsw <4 x i32> %37, %39
  %41 = icmp slt <4 x i32> %vec.ind.next.1, splat (i32 -1)
  %42 = zext <4 x i1> %41 to <4 x i32>
  %43 = add nuw nsw <4 x i32> %40, %42
  %44 = icmp slt <4 x i32> %vec.ind.next.2, splat (i32 -1)
  %45 = zext <4 x i1> %44 to <4 x i32>
  %46 = add nuw nsw <4 x i32> %43, %45
  %47 = icmp slt <4 x i32> %vec.ind.next.3, splat (i32 -1)
  %48 = zext <4 x i1> %47 to <4 x i32>
  %49 = add nuw nsw <4 x i32> %46, %48
  %50 = icmp slt <4 x i32> %vec.ind.next.4, splat (i32 -1)
  %51 = zext <4 x i1> %50 to <4 x i32>
  %52 = add nuw nsw <4 x i32> %49, %51
  %53 = icmp slt <4 x i32> %vec.ind.next.5, splat (i32 -1)
  %54 = zext <4 x i1> %53 to <4 x i32>
  %55 = add nuw nsw <4 x i32> %52, %54
  %56 = icmp slt <4 x i32> %vec.ind.next.6, splat (i32 -1)
  %57 = zext <4 x i1> %56 to <4 x i32>
  %58 = add <4 x i32> %55, %57
  %59 = icmp slt <4 x i32> %vec.ind.next.7, splat (i32 -1)
  %60 = zext <4 x i1> %59 to <4 x i32>
  %61 = add <4 x i32> %58, %60
  %62 = icmp slt <4 x i32> %vec.ind.next.8, splat (i32 -1)
  %63 = zext <4 x i1> %62 to <4 x i32>
  %64 = add <4 x i32> %61, %63
  %65 = icmp slt <4 x i32> %vec.ind.next.9, splat (i32 -1)
  %66 = zext <4 x i1> %65 to <4 x i32>
  %67 = add <4 x i32> %64, %66
  %68 = icmp slt <4 x i32> %vec.ind.next.10, splat (i32 -1)
  %69 = zext <4 x i1> %68 to <4 x i32>
  %70 = add <4 x i32> %67, %69
  %bin.rdx = add <4 x i32> %35, %70
  %71 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %bin.rdx)
  %72 = add i32 %0, 96
  %add = add i32 %0, 97
  %cmp1 = icmp slt i32 %72, -1
  %inc = zext i1 %cmp1 to i32
  %spec.select = add nuw nsw i32 %71, %inc
  %add.1 = add i32 %0, 98
  %cmp1.1 = icmp slt i32 %add, -1
  %inc.1 = zext i1 %cmp1.1 to i32
  %spec.select.1 = add nuw nsw i32 %spec.select, %inc.1
  %add.2 = add i32 %0, 99
  %cmp1.2 = icmp slt i32 %add.1, -1
  %inc.2 = zext i1 %cmp1.2 to i32
  %spec.select.2 = add nuw nsw i32 %spec.select.1, %inc.2
  %cmp1.3 = icmp slt i32 %add.2, -1
  %inc.3 = zext i1 %cmp1.3 to i32
  %spec.select.3 = add nuw nsw i32 %spec.select.2, %inc.3
  %73 = add i32 %0, 100
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %73, i32 noundef %spec.select.3)
  ret i32 %spec.select.3
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #2

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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
!9 = !{!6, !6, i64 0}
