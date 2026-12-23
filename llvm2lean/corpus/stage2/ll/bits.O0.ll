; ModuleID = 'll/bits.O0raw.ll'
source_filename = "src/bits.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [25 x i8] c"%d %d %d %d %d %x %x %x\0A\00", align 1
@.str.1 = private unnamed_addr constant [10 x i8] c"%d %u %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %0 = call i32 @llvm.ctpop.i32(i32 -252702156)
  %1 = call i32 @llvm.ctlz.i32(i32 -252702156, i1 true)
  %2 = call i32 @llvm.cttz.i32(i32 -252702156, i1 true)
  %3 = call i64 @llvm.ctpop.i64(i64 -9223372036854775807)
  %cast = trunc i64 %3 to i32
  %shr = lshr i64 -9223372036854775807, 1
  %4 = call i64 @llvm.ctlz.i64(i64 %shr, i1 true)
  %cast1 = trunc i64 %4 to i32
  %shl = shl i32 -252702156, 7
  %shr2 = lshr i32 -252702156, 25
  %or = or i32 %shl, %shr2
  %5 = call i32 @llvm.bswap.i32(i32 -252702156)
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %1, i32 noundef %2, i32 noundef %cast, i32 noundef %cast1, i32 noundef %or, i32 noundef %5, i32 noundef 13330)
  %6 = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 -16, i32 32)
  %7 = extractvalue { i32, i1 } %6, 1
  %8 = extractvalue { i32, i1 } %6, 0
  %conv = zext i1 %7 to i32
  %9 = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 1048576, i32 4096)
  %10 = extractvalue { i32, i1 } %9, 1
  %11 = extractvalue { i32, i1 } %9, 0
  %conv3 = zext i1 %10 to i32
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %conv, i32 noundef %8, i32 noundef %conv3)
  %add = add nsw i32 %0, %1
  %add5 = add nsw i32 %add, %2
  %and = and i32 %add5, 127
  ret i32 %and
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.ctpop.i32(i32) #1

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.ctlz.i32(i32, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.cttz.i32(i32, i1 immarg) #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctpop.i64(i64) #1

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctlz.i64(i64, i1 immarg) #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.bswap.i32(i32) #1

declare i32 @printf(ptr noundef, ...) #3

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32) #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #2 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
