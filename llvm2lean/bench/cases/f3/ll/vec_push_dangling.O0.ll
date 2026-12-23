; ModuleID = 'll/vec_push_dangling.O0raw.ll'
source_filename = "src/vec_push_dangling.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Vec = type { ptr, i32, i32 }

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @vec_push(ptr noundef %v, i32 noundef %x) #0 {
entry:
  %len = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 1
  %0 = load i32, ptr %len, align 8
  %cap = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 2
  %1 = load i32, ptr %cap, align 4
  %cmp = icmp eq i32 %0, %1
  br i1 %cmp, label %if.then, label %if.end8

if.then:                                          ; preds = %entry
  %cap1 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 2
  %2 = load i32, ptr %cap1, align 4
  %tobool = icmp ne i32 %2, 0
  br i1 %tobool, label %cond.true, label %cond.false

cond.true:                                        ; preds = %if.then
  %cap2 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 2
  %3 = load i32, ptr %cap2, align 4
  %mul = mul nsw i32 2, %3
  br label %cond.end

cond.false:                                       ; preds = %if.then
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %mul, %cond.true ], [ 1, %cond.false ]
  %data = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %4 = load ptr, ptr %data, align 8
  %conv = sext i32 %cond to i64
  %mul3 = mul i64 %conv, 4
  %call = call ptr @realloc(ptr noundef %4, i64 noundef %mul3) #4
  %tobool4 = icmp ne ptr %call, null
  br i1 %tobool4, label %if.end, label %if.then5

if.then5:                                         ; preds = %cond.end
  br label %return

if.end:                                           ; preds = %cond.end
  %data6 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  store ptr %call, ptr %data6, align 8
  %cap7 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 2
  store i32 %cond, ptr %cap7, align 4
  br label %if.end8

if.end8:                                          ; preds = %if.end, %entry
  %data9 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %5 = load ptr, ptr %data9, align 8
  %len10 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 1
  %6 = load i32, ptr %len10, align 8
  %inc = add nsw i32 %6, 1
  store i32 %inc, ptr %len10, align 8
  %idxprom = sext i32 %6 to i64
  %arrayidx = getelementptr inbounds i32, ptr %5, i64 %idxprom
  store i32 %x, ptr %arrayidx, align 4
  br label %return

return:                                           ; preds = %if.end8, %if.then5
  %retval.0 = phi i32 [ 1, %if.end8 ], [ 0, %if.then5 ]
  ret i32 %retval.0
}

; Function Attrs: allocsize(1)
declare ptr @realloc(ptr noundef, i64 noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @run(i32 noundef %n) #0 {
entry:
  %v = alloca %struct.Vec, align 8
  call void @llvm.memset.p0.i64(ptr align 8 %v, i8 0, i64 16, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %first.0 = phi ptr [ null, %entry ], [ %first.1, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, %i.0
  %call = call i32 @vec_push(ptr noundef %v, i32 noundef %mul)
  %tobool = icmp ne i32 %call, 0
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %for.body
  %data = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %0 = load ptr, ptr %data, align 8
  call void @free(ptr noundef %0)
  br label %return

if.end:                                           ; preds = %for.body
  %cmp1 = icmp eq i32 %i.0, 0
  br i1 %cmp1, label %if.then2, label %if.end4

if.then2:                                         ; preds = %if.end
  %data3 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %1 = load ptr, ptr %data3, align 8
  br label %if.end4

if.end4:                                          ; preds = %if.then2, %if.end
  %first.1 = phi ptr [ %1, %if.then2 ], [ %first.0, %if.end ]
  br label %for.inc

for.inc:                                          ; preds = %if.end4
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arrayidx = getelementptr inbounds i32, ptr %first.0, i64 0
  %2 = load i32, ptr %arrayidx, align 4
  br label %for.cond6

for.cond6:                                        ; preds = %for.inc11, %for.end
  %s.0 = phi i32 [ %2, %for.end ], [ %add, %for.inc11 ]
  %i5.0 = phi i32 [ 0, %for.end ], [ %inc12, %for.inc11 ]
  %len = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 1
  %3 = load i32, ptr %len, align 8
  %cmp7 = icmp slt i32 %i5.0, %3
  br i1 %cmp7, label %for.body8, label %for.end13

for.body8:                                        ; preds = %for.cond6
  %data9 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %4 = load ptr, ptr %data9, align 8
  %idxprom = sext i32 %i5.0 to i64
  %arrayidx10 = getelementptr inbounds i32, ptr %4, i64 %idxprom
  %5 = load i32, ptr %arrayidx10, align 4
  %add = add nsw i32 %s.0, %5
  br label %for.inc11

for.inc11:                                        ; preds = %for.body8
  %inc12 = add nsw i32 %i5.0, 1
  br label %for.cond6, !llvm.loop !7

for.end13:                                        ; preds = %for.cond6
  %cap14 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 2
  %6 = load i32, ptr %cap14, align 4
  %data15 = getelementptr inbounds nuw %struct.Vec, ptr %v, i32 0, i32 0
  %7 = load ptr, ptr %data15, align 8
  call void @free(ptr noundef %7)
  %add16 = add nsw i32 %s.0, %6
  br label %return

return:                                           ; preds = %for.end13, %if.then
  %retval.0 = phi i32 [ -1, %if.then ], [ %add16, %for.end13 ]
  ret i32 %retval.0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #2

declare void @free(ptr noundef) #3

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @run(i32 noundef 10)
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call)
  %and = and i32 %call, 255
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(1) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(1) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
