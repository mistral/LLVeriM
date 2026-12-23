; ModuleID = 'll/ring_buffer.O0raw.ll'
source_filename = "src/ring_buffer.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Ring = type { ptr, i32, i32, i32 }

@.str = private unnamed_addr constant [26 x i8] c"pushed=%d popped=%d s=%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @ring_new(i32 noundef %cap) #0 {
entry:
  %call = call ptr @malloc(i64 noundef 24) #4
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  call void @abort() #5
  unreachable

if.end:                                           ; preds = %entry
  %conv = zext i32 %cap to i64
  %mul = mul i64 %conv, 4
  %call1 = call ptr @malloc(i64 noundef %mul) #4
  %buf = getelementptr inbounds nuw %struct.Ring, ptr %call, i32 0, i32 0
  store ptr %call1, ptr %buf, align 8
  %buf2 = getelementptr inbounds nuw %struct.Ring, ptr %call, i32 0, i32 0
  %0 = load ptr, ptr %buf2, align 8
  %tobool3 = icmp ne ptr %0, null
  br i1 %tobool3, label %if.end5, label %if.then4

if.then4:                                         ; preds = %if.end
  call void @abort() #5
  unreachable

if.end5:                                          ; preds = %if.end
  %head = getelementptr inbounds nuw %struct.Ring, ptr %call, i32 0, i32 1
  store i32 0, ptr %head, align 8
  %count = getelementptr inbounds nuw %struct.Ring, ptr %call, i32 0, i32 2
  store i32 0, ptr %count, align 4
  %cap6 = getelementptr inbounds nuw %struct.Ring, ptr %call, i32 0, i32 3
  store i32 %cap, ptr %cap6, align 8
  ret ptr %call
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @ring_push(ptr noundef %r, i32 noundef %x) #0 {
entry:
  %count = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 2
  %0 = load i32, ptr %count, align 4
  %cap = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 3
  %1 = load i32, ptr %cap, align 8
  %cmp = icmp eq i32 %0, %1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %buf = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 0
  %2 = load ptr, ptr %buf, align 8
  %head = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 1
  %3 = load i32, ptr %head, align 8
  %count1 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 2
  %4 = load i32, ptr %count1, align 4
  %add = add i32 %3, %4
  %cap2 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 3
  %5 = load i32, ptr %cap2, align 8
  %rem = urem i32 %add, %5
  %idxprom = zext i32 %rem to i64
  %arrayidx = getelementptr inbounds nuw i32, ptr %2, i64 %idxprom
  store i32 %x, ptr %arrayidx, align 4
  %count3 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 2
  %6 = load i32, ptr %count3, align 4
  %inc = add i32 %6, 1
  store i32 %inc, ptr %count3, align 4
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ 0, %if.then ], [ 1, %if.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @ring_pop(ptr noundef %r, ptr noundef %out) #0 {
entry:
  %count = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 2
  %0 = load i32, ptr %count, align 4
  %cmp = icmp eq i32 %0, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %buf = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 0
  %1 = load ptr, ptr %buf, align 8
  %head = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 1
  %2 = load i32, ptr %head, align 8
  %idxprom = zext i32 %2 to i64
  %arrayidx = getelementptr inbounds nuw i32, ptr %1, i64 %idxprom
  %3 = load i32, ptr %arrayidx, align 4
  store i32 %3, ptr %out, align 4
  %head1 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 1
  %4 = load i32, ptr %head1, align 8
  %add = add i32 %4, 1
  %cap = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 3
  %5 = load i32, ptr %cap, align 8
  %rem = urem i32 %add, %5
  %head2 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 1
  store i32 %rem, ptr %head2, align 8
  %count3 = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 2
  %6 = load i32, ptr %count3, align 4
  %dec = add i32 %6, -1
  store i32 %dec, ptr %count3, align 4
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ 0, %if.then ], [ 1, %if.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @ring_free(ptr noundef %r) #0 {
entry:
  %buf = getelementptr inbounds nuw %struct.Ring, ptr %r, i32 0, i32 0
  %0 = load ptr, ptr %buf, align 8
  call void @free(ptr noundef %0)
  call void @free(ptr noundef %r)
  ret void
}

declare void @free(ptr noundef) #3

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca i32, align 4
  %call = call ptr @ring_new(i32 noundef 4)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %pushed.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %cmp = icmp sle i32 %i.0, 6
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call1 = call i32 @ring_push(ptr noundef %call, i32 noundef %i.0)
  %add = add nsw i32 %pushed.0, %call1
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  br label %for.cond3

for.cond3:                                        ; preds = %for.inc9, %for.end
  %s.0 = phi i32 [ 0, %for.end ], [ %s.1, %for.inc9 ]
  %popped.0 = phi i32 [ 0, %for.end ], [ %popped.1, %for.inc9 ]
  %i2.0 = phi i32 [ 0, %for.end ], [ %inc10, %for.inc9 ]
  %cmp4 = icmp slt i32 %i2.0, 2
  br i1 %cmp4, label %for.body5, label %for.end11

for.body5:                                        ; preds = %for.cond3
  %call6 = call i32 @ring_pop(ptr noundef %call, ptr noundef %x)
  %tobool = icmp ne i32 %call6, 0
  br i1 %tobool, label %if.then, label %if.end

if.then:                                          ; preds = %for.body5
  %inc7 = add nsw i32 %popped.0, 1
  %0 = load i32, ptr %x, align 4
  %add8 = add nsw i32 %s.0, %0
  br label %if.end

if.end:                                           ; preds = %if.then, %for.body5
  %s.1 = phi i32 [ %add8, %if.then ], [ %s.0, %for.body5 ]
  %popped.1 = phi i32 [ %inc7, %if.then ], [ %popped.0, %for.body5 ]
  br label %for.inc9

for.inc9:                                         ; preds = %if.end
  %inc10 = add nsw i32 %i2.0, 1
  br label %for.cond3, !llvm.loop !7

for.end11:                                        ; preds = %for.cond3
  br label %for.cond13

for.cond13:                                       ; preds = %for.inc18, %for.end11
  %pushed.1 = phi i32 [ %pushed.0, %for.end11 ], [ %add17, %for.inc18 ]
  %i12.0 = phi i32 [ 7, %for.end11 ], [ %inc19, %for.inc18 ]
  %cmp14 = icmp sle i32 %i12.0, 9
  br i1 %cmp14, label %for.body15, label %for.end20

for.body15:                                       ; preds = %for.cond13
  %call16 = call i32 @ring_push(ptr noundef %call, i32 noundef %i12.0)
  %add17 = add nsw i32 %pushed.1, %call16
  br label %for.inc18

for.inc18:                                        ; preds = %for.body15
  %inc19 = add nsw i32 %i12.0, 1
  br label %for.cond13, !llvm.loop !8

for.end20:                                        ; preds = %for.cond13
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.end20
  %s.2 = phi i32 [ %s.0, %for.end20 ], [ %add24, %while.body ]
  %popped.2 = phi i32 [ %popped.0, %for.end20 ], [ %inc23, %while.body ]
  %call21 = call i32 @ring_pop(ptr noundef %call, ptr noundef %x)
  %tobool22 = icmp ne i32 %call21, 0
  br i1 %tobool22, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %inc23 = add nsw i32 %popped.2, 1
  %mul = mul nsw i32 %s.2, 2
  %1 = load i32, ptr %x, align 4
  %add24 = add nsw i32 %mul, %1
  br label %while.cond, !llvm.loop !9

while.end:                                        ; preds = %while.cond
  call void @ring_free(ptr noundef %call)
  %call25 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %pushed.1, i32 noundef %popped.2, i32 noundef %s.2)
  ret i32 %s.2
}

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(0) }
attributes #5 = { noreturn nounwind }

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
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
