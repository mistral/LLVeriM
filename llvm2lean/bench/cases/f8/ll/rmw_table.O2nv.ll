; ModuleID = 'src/rmw_table.c'
source_filename = "src/rmw_table.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = dso_local global i32 5, align 4
@u = dso_local global i32 -16, align 4
@c8 = dso_local global i8 127, align 1
@g64 = dso_local global i64 1, align 8
@d = dso_local global double 1.000000e+00, align 8
@.str = private unnamed_addr constant [12 x i8] c"xchg %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [11 x i8] c"add %d %d\0A\00", align 1
@.str.2 = private unnamed_addr constant [11 x i8] c"sub %d %d\0A\00", align 1
@.str.3 = private unnamed_addr constant [11 x i8] c"and %d %d\0A\00", align 1
@.str.4 = private unnamed_addr constant [10 x i8] c"or %d %d\0A\00", align 1
@.str.5 = private unnamed_addr constant [11 x i8] c"xor %d %d\0A\00", align 1
@.str.6 = private unnamed_addr constant [12 x i8] c"nand %d %d\0A\00", align 1
@.str.7 = private unnamed_addr constant [11 x i8] c"max %d %d\0A\00", align 1
@.str.8 = private unnamed_addr constant [11 x i8] c"min %d %d\0A\00", align 1
@.str.9 = private unnamed_addr constant [12 x i8] c"umax %u %u\0A\00", align 1
@.str.10 = private unnamed_addr constant [12 x i8] c"umin %u %u\0A\00", align 1
@.str.11 = private unnamed_addr constant [14 x i8] c"cas %d %d %d\0A\00", align 1
@.str.12 = private unnamed_addr constant [12 x i8] c"casw %d %d\0A\00", align 1
@.str.13 = private unnamed_addr constant [12 x i8] c"add8 %d %d\0A\00", align 1
@.str.14 = private unnamed_addr constant [17 x i8] c"add64 %lld %lld\0A\00", align 1
@.str.15 = private unnamed_addr constant [12 x i8] c"fadd %d %d\0A\00", align 1
@.str.16 = private unnamed_addr constant [12 x i8] c"fsub %d %d\0A\00", align 1
@p = dso_local global ptr null, align 8
@.str.17 = private unnamed_addr constant [13 x i8] c"xchgp %d %d\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 256) i32 @main() local_unnamed_addr #0 {
entry:
  %0 = atomicrmw xchg ptr @g, i32 7 seq_cst, align 4
  %1 = load i32, ptr @g, align 4, !tbaa !9
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %0, i32 noundef %1)
  %2 = atomicrmw add ptr @g, i32 3 acq_rel, align 4
  %3 = load i32, ptr @g, align 4, !tbaa !9
  %call3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %2, i32 noundef %3)
  %4 = atomicrmw sub ptr @g, i32 4 acquire, align 4
  %5 = load i32, ptr @g, align 4, !tbaa !9
  %call6 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %4, i32 noundef %5)
  %6 = atomicrmw and ptr @g, i32 5 release, align 4
  %7 = load i32, ptr @g, align 4, !tbaa !9
  %call9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %6, i32 noundef %7)
  %8 = atomicrmw or ptr @g, i32 3 monotonic, align 4
  %9 = load i32, ptr @g, align 4, !tbaa !9
  %call12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %8, i32 noundef %9)
  %10 = atomicrmw xor ptr @g, i32 5 seq_cst, align 4
  %11 = load i32, ptr @g, align 4, !tbaa !9
  %call15 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %10, i32 noundef %11)
  %12 = atomicrmw nand ptr @g, i32 7 seq_cst, align 4
  %13 = load i32, ptr @g, align 4, !tbaa !9
  %call18 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i32 noundef %12, i32 noundef %13)
  %14 = atomicrmw max ptr @g, i32 -1 seq_cst, align 4
  %15 = load i32, ptr @g, align 4, !tbaa !9
  %call21 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %14, i32 noundef %15)
  %16 = atomicrmw min ptr @g, i32 -8 seq_cst, align 4
  %17 = load i32, ptr @g, align 4, !tbaa !9
  %call24 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %16, i32 noundef %17)
  %18 = atomicrmw umax ptr @u, i32 5 seq_cst, align 4
  %19 = load i32, ptr @u, align 4, !tbaa !9
  %call27 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.9, i32 noundef %18, i32 noundef %19)
  %20 = atomicrmw umin ptr @u, i32 5 seq_cst, align 4
  %21 = load i32, ptr @u, align 4, !tbaa !9
  %call30 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.10, i32 noundef %20, i32 noundef %21)
  %22 = cmpxchg ptr @g, i32 -8, i32 100 seq_cst seq_cst, align 4
  %23 = extractvalue { i32, i1 } %22, 1
  %24 = extractvalue { i32, i1 } %22, 0
  %conv = zext i1 %23 to i32
  %25 = load i32, ptr @g, align 4, !tbaa !9
  %call32 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.11, i32 noundef %conv, i32 noundef %24, i32 noundef %25)
  %26 = cmpxchg ptr @g, i32 5, i32 200 acq_rel acquire, align 4
  %27 = extractvalue { i32, i1 } %26, 1
  %28 = extractvalue { i32, i1 } %26, 0
  %conv39 = zext i1 %27 to i32
  %29 = load i32, ptr @g, align 4, !tbaa !9
  %call40 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.11, i32 noundef %conv39, i32 noundef %28, i32 noundef %29)
  %30 = load atomic i32, ptr @g monotonic, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.cond, %entry
  %e.2 = phi i32 [ %30, %entry ], [ %33, %while.cond ]
  %add = add nsw i32 %e.2, 1
  %31 = cmpxchg weak ptr @g, i32 %e.2, i32 %add seq_cst monotonic, align 4
  %32 = extractvalue { i32, i1 } %31, 1
  %33 = extractvalue { i32, i1 } %31, 0
  br i1 %32, label %while.end, label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  %34 = load i32, ptr @g, align 4, !tbaa !9
  %call48 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.12, i32 noundef %e.2, i32 noundef %34)
  %35 = atomicrmw add ptr @c8, i8 1 seq_cst, align 1
  %conv51 = sext i8 %35 to i32
  %36 = load i8, ptr @c8, align 1, !tbaa !13
  %conv52 = sext i8 %36 to i32
  %call53 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.13, i32 noundef %conv51, i32 noundef %conv52)
  %37 = atomicrmw add ptr @g64, i64 1099511627776 seq_cst, align 8
  %38 = load i64, ptr @g64, align 8, !tbaa !14
  %call56 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.14, i64 noundef %37, i64 noundef %38)
  %39 = atomicrmw fadd ptr @d, double 1.500000e+00 seq_cst, align 8
  %mul = fmul double %39, 1.000000e+02
  %conv59 = fptosi double %mul to i32
  %40 = load double, ptr @d, align 8, !tbaa !16
  %mul60 = fmul double %40, 1.000000e+02
  %conv61 = fptosi double %mul60 to i32
  %call62 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.15, i32 noundef %conv59, i32 noundef %conv61)
  %41 = atomicrmw fsub ptr @d, double 2.500000e-01 seq_cst, align 8
  %mul65 = fmul double %41, 1.000000e+02
  %conv66 = fptosi double %mul65 to i32
  %42 = load double, ptr @d, align 8, !tbaa !16
  %mul67 = fmul double %42, 1.000000e+02
  %conv68 = fptosi double %mul67 to i32
  %call69 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.16, i32 noundef %conv66, i32 noundef %conv68)
  %43 = atomicrmw xchg ptr @p, ptr @g seq_cst, align 8
  %cmp = icmp eq ptr %43, null
  %conv72 = zext i1 %cmp to i32
  %44 = load ptr, ptr @p, align 8, !tbaa !18
  %cmp73 = icmp eq ptr %44, @g
  %conv74 = zext i1 %cmp73 to i32
  %call75 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %conv72, i32 noundef %conv74)
  %45 = load i32, ptr @g, align 4, !tbaa !9
  %and = and i32 %45, 255
  ret i32 %and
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
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = !{!7, !7, i64 0}
!14 = !{!15, !15, i64 0}
!15 = !{!"long long", !7, i64 0}
!16 = !{!17, !17, i64 0}
!17 = !{!"double", !7, i64 0}
!18 = !{!19, !19, i64 0}
!19 = !{!"p1 int", !20, i64 0}
!20 = !{!"any pointer", !7, i64 0}
