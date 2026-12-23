; ModuleID = 'll/bitfields.O0raw.ll'
source_filename = "src/bitfields.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.B = type { i64 }

@.str = private unnamed_addr constant [21 x i8] c"%u %d %u %u %llu %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca %struct.B, align 8
  call void @llvm.memset.p0.i64(ptr align 8 %x, i8 0, i64 8, i1 false)
  %bf.load = load i64, ptr %x, align 8
  %bf.clear = and i64 %bf.load, -8
  %bf.set = or i64 %bf.clear, 1
  store i64 %bf.set, ptr %x, align 8
  %bf.load1 = load i64, ptr %x, align 8
  %bf.clear2 = and i64 %bf.load1, -249
  %bf.set3 = or i64 %bf.clear2, 232
  store i64 %bf.set3, ptr %x, align 8
  %bf.load4 = load i64, ptr %x, align 8
  %bf.clear5 = and i64 %bf.load4, -1048321
  %bf.set6 = or i64 %bf.clear5, 1048320
  store i64 %bf.set6, ptr %x, align 8
  %bf.load7 = load i64, ptr %x, align 8
  %bf.clear8 = and i64 %bf.load7, -1048577
  %bf.set9 = or i64 %bf.clear8, 1048576
  store i64 %bf.set9, ptr %x, align 8
  %bf.load10 = load i64, ptr %x, align 8
  %bf.clear11 = and i64 %bf.load10, -2305843009211596801
  %bf.set12 = or i64 %bf.clear11, 163971058431426560
  store i64 %bf.set12, ptr %x, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %acc.0 = phi i32 [ 0, %entry ], [ %add38, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc49, %for.inc ]
  %cmp = icmp slt i32 %i.0, 10
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %bf.load13 = load i64, ptr %x, align 8
  %bf.clear14 = and i64 %bf.load13, 7
  %bf.cast = trunc i64 %bf.clear14 to i32
  %add = add nsw i32 %bf.cast, 3
  %0 = zext i32 %add to i64
  %bf.load15 = load i64, ptr %x, align 8
  %bf.value = and i64 %0, 7
  %bf.clear16 = and i64 %bf.load15, -8
  %bf.set17 = or i64 %bf.clear16, %bf.value
  store i64 %bf.set17, ptr %x, align 8
  %bf.result.cast = trunc i64 %bf.value to i32
  %bf.load18 = load i64, ptr %x, align 8
  %bf.lshr = lshr i64 %bf.load18, 8
  %bf.clear19 = and i64 %bf.lshr, 4095
  %bf.cast20 = trunc i64 %bf.clear19 to i32
  %sub = sub nsw i32 %bf.cast20, 17
  %1 = zext i32 %sub to i64
  %bf.load21 = load i64, ptr %x, align 8
  %bf.value22 = and i64 %1, 4095
  %bf.shl = shl i64 %bf.value22, 8
  %bf.clear23 = and i64 %bf.load21, -1048321
  %bf.set24 = or i64 %bf.clear23, %bf.shl
  store i64 %bf.set24, ptr %x, align 8
  %bf.result.cast25 = trunc i64 %bf.value22 to i32
  %bf.load26 = load i64, ptr %x, align 8
  %bf.clear27 = and i64 %bf.load26, 7
  %bf.cast28 = trunc i64 %bf.clear27 to i32
  %bf.load29 = load i64, ptr %x, align 8
  %bf.lshr30 = lshr i64 %bf.load29, 8
  %bf.clear31 = and i64 %bf.lshr30, 4095
  %bf.cast32 = trunc i64 %bf.clear31 to i32
  %add33 = add nsw i32 %bf.cast28, %bf.cast32
  %bf.load34 = load i64, ptr %x, align 8
  %bf.shl35 = shl i64 %bf.load34, 56
  %bf.ashr = ashr i64 %bf.shl35, 59
  %bf.cast36 = trunc i64 %bf.ashr to i32
  %add37 = add i32 %add33, %bf.cast36
  %add38 = add i32 %acc.0, %add37
  %bf.load39 = load i64, ptr %x, align 8
  %bf.shl40 = shl i64 %bf.load39, 56
  %bf.ashr41 = ashr i64 %bf.shl40, 59
  %bf.cast42 = trunc i64 %bf.ashr41 to i32
  %inc = add nsw i32 %bf.cast42, 1
  %2 = zext i32 %inc to i64
  %bf.load43 = load i64, ptr %x, align 8
  %bf.value44 = and i64 %2, 31
  %bf.shl45 = shl i64 %bf.value44, 3
  %bf.clear46 = and i64 %bf.load43, -249
  %bf.set47 = or i64 %bf.clear46, %bf.shl45
  store i64 %bf.set47, ptr %x, align 8
  %bf.result.shl = shl i64 %bf.value44, 59
  %bf.result.ashr = ashr i64 %bf.result.shl, 59
  %bf.result.cast48 = trunc i64 %bf.result.ashr to i32
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc49 = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %bf.load50 = load i64, ptr %x, align 8
  %bf.clear51 = and i64 %bf.load50, 7
  %bf.cast52 = trunc i64 %bf.clear51 to i32
  %bf.load53 = load i64, ptr %x, align 8
  %bf.shl54 = shl i64 %bf.load53, 56
  %bf.ashr55 = ashr i64 %bf.shl54, 59
  %bf.cast56 = trunc i64 %bf.ashr55 to i32
  %bf.load57 = load i64, ptr %x, align 8
  %bf.lshr58 = lshr i64 %bf.load57, 8
  %bf.clear59 = and i64 %bf.lshr58, 4095
  %bf.cast60 = trunc i64 %bf.clear59 to i32
  %bf.load61 = load i64, ptr %x, align 8
  %bf.lshr62 = lshr i64 %bf.load61, 20
  %bf.clear63 = and i64 %bf.lshr62, 1
  %bf.cast64 = trunc i64 %bf.clear63 to i32
  %bf.load65 = load i64, ptr %x, align 8
  %bf.lshr66 = lshr i64 %bf.load65, 21
  %bf.clear67 = and i64 %bf.lshr66, 1099511627775
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %bf.cast52, i32 noundef %bf.cast56, i32 noundef %bf.cast60, i32 noundef %bf.cast64, i64 noundef %bf.clear67, i32 noundef 8)
  %and = and i32 %acc.0, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #1

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
