; ModuleID = 'll/rmw_table.O0raw.ll'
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

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %0 = atomicrmw xchg ptr @g, i32 7 seq_cst, align 4
  %1 = load i32, ptr @g, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %1)
  %2 = atomicrmw add ptr @g, i32 3 acq_rel, align 4
  %3 = load i32, ptr @g, align 4
  %call3 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %2, i32 noundef %3)
  %4 = atomicrmw sub ptr @g, i32 4 acquire, align 4
  %5 = load i32, ptr @g, align 4
  %call6 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %4, i32 noundef %5)
  %6 = atomicrmw and ptr @g, i32 5 release, align 4
  %7 = load i32, ptr @g, align 4
  %call9 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %6, i32 noundef %7)
  %8 = atomicrmw or ptr @g, i32 3 monotonic, align 4
  %9 = load i32, ptr @g, align 4
  %call12 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %8, i32 noundef %9)
  %10 = atomicrmw xor ptr @g, i32 5 seq_cst, align 4
  %11 = load i32, ptr @g, align 4
  %call15 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %10, i32 noundef %11)
  %12 = atomicrmw nand ptr @g, i32 7 seq_cst, align 4
  %13 = load i32, ptr @g, align 4
  %call18 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i32 noundef %12, i32 noundef %13)
  %14 = atomicrmw max ptr @g, i32 -1 seq_cst, align 4
  %15 = load i32, ptr @g, align 4
  %call21 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %14, i32 noundef %15)
  %16 = atomicrmw min ptr @g, i32 -8 seq_cst, align 4
  %17 = load i32, ptr @g, align 4
  %call24 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %16, i32 noundef %17)
  %18 = atomicrmw umax ptr @u, i32 5 seq_cst, align 4
  %19 = load i32, ptr @u, align 4
  %call27 = call i32 (ptr, ...) @printf(ptr noundef @.str.9, i32 noundef %18, i32 noundef %19)
  %20 = atomicrmw umin ptr @u, i32 5 seq_cst, align 4
  %21 = load i32, ptr @u, align 4
  %call30 = call i32 (ptr, ...) @printf(ptr noundef @.str.10, i32 noundef %20, i32 noundef %21)
  %22 = cmpxchg ptr @g, i32 -8, i32 100 seq_cst seq_cst, align 4
  %23 = extractvalue { i32, i1 } %22, 0
  %24 = extractvalue { i32, i1 } %22, 1
  br i1 %24, label %cmpxchg.continue, label %cmpxchg.store_expected

cmpxchg.store_expected:                           ; preds = %entry
  br label %cmpxchg.continue

cmpxchg.continue:                                 ; preds = %cmpxchg.store_expected, %entry
  %e.0 = phi i32 [ -8, %entry ], [ %23, %cmpxchg.store_expected ]
  %storedv = zext i1 %24 to i8
  %loadedv = icmp ne i8 %storedv, 0
  %conv = zext i1 %loadedv to i32
  %25 = load i32, ptr @g, align 4
  %call32 = call i32 (ptr, ...) @printf(ptr noundef @.str.11, i32 noundef %conv, i32 noundef %e.0, i32 noundef %25)
  %26 = cmpxchg ptr @g, i32 5, i32 200 acq_rel acquire, align 4
  %27 = extractvalue { i32, i1 } %26, 0
  %28 = extractvalue { i32, i1 } %26, 1
  br i1 %28, label %cmpxchg.continue36, label %cmpxchg.store_expected35

cmpxchg.store_expected35:                         ; preds = %cmpxchg.continue
  br label %cmpxchg.continue36

cmpxchg.continue36:                               ; preds = %cmpxchg.store_expected35, %cmpxchg.continue
  %e.1 = phi i32 [ 5, %cmpxchg.continue ], [ %27, %cmpxchg.store_expected35 ]
  %storedv37 = zext i1 %28 to i8
  %loadedv38 = icmp ne i8 %storedv37, 0
  %conv39 = zext i1 %loadedv38 to i32
  %29 = load i32, ptr @g, align 4
  %call40 = call i32 (ptr, ...) @printf(ptr noundef @.str.11, i32 noundef %conv39, i32 noundef %e.1, i32 noundef %29)
  %30 = load atomic i32, ptr @g monotonic, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.body, %cmpxchg.continue36
  %e.2 = phi i32 [ %30, %cmpxchg.continue36 ], [ %e.3, %while.body ]
  %add = add nsw i32 %e.2, 1
  %31 = cmpxchg weak ptr @g, i32 %e.2, i32 %add seq_cst monotonic, align 4
  %32 = extractvalue { i32, i1 } %31, 0
  %33 = extractvalue { i32, i1 } %31, 1
  br i1 %33, label %cmpxchg.continue45, label %cmpxchg.store_expected44

cmpxchg.store_expected44:                         ; preds = %while.cond
  br label %cmpxchg.continue45

cmpxchg.continue45:                               ; preds = %cmpxchg.store_expected44, %while.cond
  %e.3 = phi i32 [ %e.2, %while.cond ], [ %32, %cmpxchg.store_expected44 ]
  %storedv46 = zext i1 %33 to i8
  %loadedv47 = icmp ne i8 %storedv46, 0
  %lnot = xor i1 %loadedv47, true
  br i1 %lnot, label %while.body, label %while.end

while.body:                                       ; preds = %cmpxchg.continue45
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %cmpxchg.continue45
  %34 = load i32, ptr @g, align 4
  %call48 = call i32 (ptr, ...) @printf(ptr noundef @.str.12, i32 noundef %e.3, i32 noundef %34)
  %35 = atomicrmw add ptr @c8, i8 1 seq_cst, align 1
  %conv51 = sext i8 %35 to i32
  %36 = load i8, ptr @c8, align 1
  %conv52 = sext i8 %36 to i32
  %call53 = call i32 (ptr, ...) @printf(ptr noundef @.str.13, i32 noundef %conv51, i32 noundef %conv52)
  %37 = atomicrmw add ptr @g64, i64 1099511627776 seq_cst, align 8
  %38 = load i64, ptr @g64, align 8
  %call56 = call i32 (ptr, ...) @printf(ptr noundef @.str.14, i64 noundef %37, i64 noundef %38)
  %39 = atomicrmw fadd ptr @d, double 1.500000e+00 seq_cst, align 8
  %mul = fmul double %39, 1.000000e+02
  %conv59 = fptosi double %mul to i32
  %40 = load double, ptr @d, align 8
  %mul60 = fmul double %40, 1.000000e+02
  %conv61 = fptosi double %mul60 to i32
  %call62 = call i32 (ptr, ...) @printf(ptr noundef @.str.15, i32 noundef %conv59, i32 noundef %conv61)
  %41 = atomicrmw fsub ptr @d, double 2.500000e-01 seq_cst, align 8
  %mul65 = fmul double %41, 1.000000e+02
  %conv66 = fptosi double %mul65 to i32
  %42 = load double, ptr @d, align 8
  %mul67 = fmul double %42, 1.000000e+02
  %conv68 = fptosi double %mul67 to i32
  %call69 = call i32 (ptr, ...) @printf(ptr noundef @.str.16, i32 noundef %conv66, i32 noundef %conv68)
  %43 = atomicrmw xchg ptr @p, ptr @g seq_cst, align 8
  %cmp = icmp eq ptr %43, null
  %conv72 = zext i1 %cmp to i32
  %44 = load ptr, ptr @p, align 8
  %cmp73 = icmp eq ptr %44, @g
  %conv74 = zext i1 %cmp73 to i32
  %call75 = call i32 (ptr, ...) @printf(ptr noundef @.str.17, i32 noundef %conv72, i32 noundef %conv74)
  %45 = load i32, ptr @g, align 4
  %and = and i32 %45, 255
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
